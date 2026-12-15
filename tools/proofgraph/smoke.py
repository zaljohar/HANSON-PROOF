"""Exercise the generated static site with a real headless browser."""
import argparse
from pathlib import Path
import shutil

from playwright.sync_api import sync_playwright, expect


def check_main_hypothesis(page):
    label = "Con(ZF + two Berkeley cardinals)"
    lean_type = "Boffa.RelationalLogic.Consistent Berkeley.theoryTwo"
    node = page.locator('svg [data-key="?hyp0"]')
    text = node.locator("text").filter(has_text=label)
    expect(text).to_be_visible()
    expect(text).to_have_text(label)
    expect(page.locator(".arg")).to_be_visible()
    expect(page.locator(".arg")).to_have_text(label)
    node.locator("rect.box").click()
    expect(page.locator("h1")).to_have_text(label)
    details = page.locator("#details details").filter(has_text=lean_type)
    summary = details.locator("summary")
    expect(summary).to_be_visible()
    if details.get_attribute("open") is None:
        summary.click()
    expect(details.locator("pre")).to_be_visible()
    expect(details.locator("pre")).to_have_text("h : " + lean_type)
    expect(page.locator("#back")).to_be_visible()
    page.locator("#back").click()
    expect(page.locator("h1")).to_have_text("Berkeley.main")


def test_site(page, url, sha):
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.goto(url)
    expect(page.locator("h1")).to_have_text("Berkeley.main", timeout=30000)
    assert page.locator("#github").get_attribute("href").endswith(sha)
    assert "BerkeleyConstruction.lean#L" in page.locator(".source").get_attribute("href")
    check_main_hypothesis(page)
    page.locator('[data-key="Berkeley.construction"] rect.box').click()
    expect(page.locator("h1")).to_have_text("Berkeley.construction")
    page.locator('nav [data-mode="deps"]').click()
    expect(page.locator("#next")).to_be_enabled()
    page.locator("#next").click()
    expect(page.locator("#prev")).to_be_enabled()
    page.locator("#filter").select_option("theorems")
    assert page.locator(".node").count() > 1
    page.locator('nav [data-mode="users"]').click()
    expect(page.locator('[data-key="Berkeley.countableShift"]')).to_be_visible()
    page.locator('nav [data-mode="overview"]').click()
    page.locator('nav [data-mode="foundation"]').click()
    for key in ["Quot.sound", "Classical.choice", "propext"]:
        expect(page.locator(f'[data-key="{key}"]')).to_be_visible()
    check_main_hypothesis(page)
    page.locator('[data-name="Quot.sound"]').first.click()
    expect(page.locator("h1")).to_have_text("Quot.sound")
    expect(page.locator('[data-key="funext"]')).to_be_visible()
    page.locator("#search").fill("Berkeley.smaller_level")
    page.locator("#search").press("Enter")
    expect(page.locator("h1")).to_have_text("Berkeley.smaller_level")
    page.locator('[data-action="trace"]').click()
    expect(page.locator('[data-key="Berkeley.main"]')).to_be_visible()
    page.locator("#plus").click()
    expect(page.locator("#fit")).to_have_text("125%")
    page.locator("#fit").click()
    with page.expect_download() as pending:
        page.locator("#save").click()
    assert "BerkeleyVSmaller.lean#L" in Path(pending.value.path()).read_text()
    page.locator("#audit").click()
    expect(page.locator("dialog")).to_be_visible()
    page.keyboard.press("Escape")
    page.set_viewport_size({"width": 390, "height": 844})
    page.locator('nav [data-mode="overview"]').click()
    expect(page.locator('[data-key="Berkeley.main"]')).to_be_visible()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert not errors, errors
    print("BROWSER_CHECKS_PASS", url, sha)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("url")
    args.add_argument("sha")
    opts = args.parse_args()
    with sync_playwright() as pw:
        executable = shutil.which("chromium") or shutil.which("google-chrome")
        browser = pw.chromium.launch(executable_path=executable)
        test_site(browser.new_page(viewport={"width": 1440, "height": 930}), opts.url, opts.sha)
        browser.close()
