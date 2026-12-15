"""Exercise the generated static site with a real headless browser."""
import argparse
from pathlib import Path
import re
import shutil
import xml.etree.ElementTree as ET

from playwright.sync_api import sync_playwright, expect


THEORY = "Boffa.BoffaTheory."
ROOT = THEORY + "conBoffa_of_conZF"
CONVERSE = THEORY + "conZF_of_conBoffa"
CONCLUSION = THEORY + "ConBoffa"
HYPOTHESIS = THEORY + "ConZF"
VIA_ZFC = THEORY + "conBoffa_of_conZFC"
ZF_TO_ZFC = THEORY + "conZFC_of_conZF"


def node(page, key):
    return page.locator(f'#canvas svg [data-key="{key}"]')


def view(page, mode):
    button = page.locator(f'nav [data-mode="{mode}"]')
    button.click()
    expect(button).to_have_attribute("aria-pressed", "true")


def search(page, key):
    page.locator("#search").fill(key)
    page.locator("#search").press("Enter")
    expect(page.locator("#details h1")).to_have_text(key)
    expect(node(page, key)).to_be_visible()


def check_conclusion(page):
    expect(page.locator("#details h1")).to_have_text(ROOT)
    definition = page.locator("#details a.conclusion")
    expect(definition).to_have_text("Con(Boffa)")
    expect(definition).to_have_attribute("href", "#deps/" + CONCLUSION)
    result = page.locator("#result")
    expect(result).to_be_visible()
    expect(result).to_contain_text("Con(ZF) → Con(Boffa)")
    for label in ("CONCLUSION", "Con(Boffa)"):
        text = node(page, ROOT).locator("text").filter(has_text=label)
        expect(text).to_be_visible()
        expect(text).to_have_text(label)
    expect(node(page, CONVERSE)).to_have_count(0)


def check_hypothesis(page):
    label = "Con(ZF)"
    premise = node(page, "?hyp0")
    text = premise.locator("text").filter(has_text=label)
    expect(text).to_be_visible()
    expect(text).to_have_text(label)
    expect(page.locator(".arg")).to_be_visible()
    expect(page.locator(".arg")).to_have_text(label)
    premise.locator("rect.box").click()
    expect(page.locator("#details h1")).to_have_text(label)
    details = page.locator("#details details").filter(has_text=HYPOTHESIS)
    summary = details.locator("summary")
    expect(summary).to_be_visible()
    if details.get_attribute("open") is None:
        summary.click()
    expect(details.locator("pre")).to_be_visible()
    # The implication has no named binder. Only the type is significant.
    expect(details.locator("pre")).to_have_text(re.compile(re.escape(HYPOTHESIS) + r"\s*$"))
    page.locator("#back").click()
    expect(page.locator("#details h1")).to_have_text(ROOT)


def test_site(page, url, sha):
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.goto(url)
    expect(page.locator("#details h1")).to_have_text(ROOT, timeout=30000)
    assert page.locator("#github").get_attribute("href").endswith(sha)
    assert "BoffaForward.lean#L" in page.locator("#details .source").get_attribute("href")
    check_conclusion(page)
    for key in (VIA_ZFC, ZF_TO_ZFC):
        expect(node(page, key)).to_be_visible()
    check_hypothesis(page)
    page.locator("#details a.conclusion").click()
    expect(page.locator("#details h1")).to_have_text(CONCLUSION)
    expect(node(page, CONCLUSION)).to_be_visible()

    view(page, "overview")
    view(page, "deps")
    expect(page.locator("#details h1")).to_have_text(ROOT)
    for key in (HYPOTHESIS, CONCLUSION, VIA_ZFC, ZF_TO_ZFC):
        expect(node(page, key)).to_be_visible()
    expect(node(page, CONVERSE)).to_have_count(0)
    page.locator("#filter").select_option("theorems")
    for key in (VIA_ZFC, ZF_TO_ZFC):
        expect(node(page, key)).to_be_visible()
    expect(node(page, CONCLUSION)).to_have_count(0)

    node(page, VIA_ZFC).locator("rect.box").click()
    expect(page.locator("#details h1")).to_have_text(VIA_ZFC)
    view(page, "users")
    expect(node(page, ROOT)).to_be_visible()
    view(page, "deps")
    expect(page.locator("#details h1")).to_have_text(VIA_ZFC)
    expect(page.locator("#next")).to_be_enabled()
    page.locator("#next").click()
    expect(page.locator("#prev")).to_be_enabled()
    page.locator("#filter").select_option("theorems")
    assert page.locator("#canvas .node").count() > 1

    view(page, "overview")
    view(page, "foundation")
    for key in ("Quot.sound", "Classical.choice", "propext"):
        expect(node(page, key)).to_be_visible()
    check_conclusion(page)
    check_hypothesis(page)
    page.locator('#details [data-name="Quot.sound"][data-action="path"]').first.click()
    expect(page.locator("#details h1")).to_have_text("Quot.sound")
    expect(node(page, ROOT)).to_be_visible()
    expect(node(page, "Quot.sound")).to_be_visible()
    expect(page.locator("#canvas .edge").first).to_be_visible()

    # The converse is independently searchable and has no path from the forward proof.
    search(page, CONVERSE)
    expect(node(page, ROOT)).to_have_count(0)
    expect(page.locator('#details [data-action="trace"]')).to_have_count(0)
    search(page, VIA_ZFC)
    page.locator('#details [data-action="trace"]').click()
    expect(node(page, ROOT)).to_be_visible()
    expect(node(page, VIA_ZFC)).to_be_visible()
    page.locator("#plus").click()
    expect(page.locator("#fit")).to_have_text("125%")
    page.locator("#fit").click()
    expect(page.locator("#fit")).to_have_text("100%")
    with page.expect_download() as pending:
        page.locator("#save").click()
    svg = ET.parse(Path(pending.value.path())).getroot()
    assert svg.tag == "{http://www.w3.org/2000/svg}svg"
    assert {ROOT, VIA_ZFC} <= {item.get("data-key") for item in svg.iter()}
    links = [item.get("href", "") for item in svg.iter()]
    for filename in ("BoffaForward.lean", "InternalTreeFiniteAgreement.lean"):
        assert any(filename + "#L" in link for link in links), filename

    page.locator("#audit").click()
    expect(page.locator("dialog")).to_be_visible()
    page.keyboard.press("Escape")
    page.set_viewport_size({"width": 390, "height": 844})
    view(page, "overview")
    expect(node(page, ROOT)).to_be_visible()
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
