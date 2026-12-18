import Theory
import Boffa.BoffaForward

namespace ZFBridge
open Boffa.BoffaTheory

theorem conZFF_of_conZF (h : ConZF) : ConZFF :=
  conZFF_of_conBoffa (conBoffa_of_conZF h)

theorem equiconsistency : ConZFF ↔ ConZF :=
  ⟨conZF_of_conZFF, conZFF_of_conZF⟩

end ZFBridge
