import Mathlib
abbrev B := ↥(algebraicClosure ℚ ℂ)
#synth IsAlgClosed ℂ
#synth IsAlgClosure ℚ B
#check algebraicClosure.isAlgClosure
#check IsAlgClosure.normal
#check AlgEquiv.restrictNormal
#check Complex.conjAe
#check HasEnoughRootsOfUnity.prim
#check fixingSubgroup
#check Subgroup.commutator_le
#check map_derivedSeries_eq
#check IsConj.map
#check AlgEquiv.mul_apply
#check AlgEquiv.inv_apply_self
