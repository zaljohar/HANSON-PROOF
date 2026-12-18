import Lean
import ZFBridge
open ZFBridge
#print ZFBridge.Clauses
#print ZFBridge.Images
#print ZFBridge.theoryF
#print Boffa.RelationalLogic.Consistent
#check ZFBridge.expansion
#check ZFBridge.modelsF
#check ZFBridge.forget_name
#print axioms ZFBridge.forget_name
#check ZFBridge.same_carrier
#check ZFBridge.conZFF_of_conBoffa
#check ZFBridge.conZF_of_conZFF
#check Boffa.BoffaTheory.conBoffa_of_conZF
#check ZFBridge.equiconsistency
#print axioms ZFBridge.expansion
#print axioms ZFBridge.modelsF
#print axioms ZFBridge.same_carrier
#print axioms ZFBridge.conZFF_of_conBoffa
#print axioms ZFBridge.conZF_of_conZFF
#print axioms Boffa.BoffaTheory.conBoffa_of_conZF
#print axioms ZFBridge.equiconsistency
#check ZFBridge.no_diagonal
#print axioms ZFBridge.no_diagonal

open Lean in
run_cmd do
  for n in [``ZFBridge.equiconsistency, ``ZFBridge.same_carrier,
            ``ZFBridge.no_diagonal, ``ZFBridge.expansion] do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {n}"
