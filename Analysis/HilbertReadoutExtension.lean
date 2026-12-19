module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A canonical Hilbert-space source for a readout controlled by the
actual value image of a linear family. The range closure, dense map,
continuous extension and Hilbert Riesz vector are constructed explicitly.
No closedness/regularity of the underlying family is assumed. The norm
hypothesis is displayed here and is derived from the genuine elliptic
point estimate in the downstream application.
Reuse: Mathlib dense linear extension and Hilbert Riesz, Apache-2.0.
New assembly: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open Set Filter
open scoped InnerProductSpace Topology

variable {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

 def readoutRangeClosure (L : X →L[ℝ] Y) : ClosedSubmodule ℝ Y :=
  { toSubmodule := (LinearMap.range L.toLinearMap).topologicalClosure
    isClosed' := Submodule.isClosed_topologicalClosure _ }

 instance readoutRangeClosure_completeSpace (L : X →L[ℝ] Y) :
    CompleteSpace (readoutRangeClosure L).toSubmodule :=
  (readoutRangeClosure L).isClosed.completeSpace_coe

 def readoutDenseMap (L : X →L[ℝ] Y) :
    X →L[ℝ] (readoutRangeClosure L).toSubmodule :=
  L.codRestrict (readoutRangeClosure L).toSubmodule
    (fun z => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z))

 theorem readoutDenseMap_denseRange (L : X →L[ℝ] Y) : DenseRange (readoutDenseMap L) := by
  let g := L.toLinearMap
  have hd : DenseRange (Set.inclusion
      (show Set.range g ⊆ closure (Set.range g) from subset_closure)) :=
    (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  have hs : Function.Surjective (fun z => (⟨g z,⟨z,rfl⟩⟩ : Set.range g)) := by
    rintro ⟨y,z,rfl⟩
    exact ⟨z,rfl⟩
  exact hd.comp hs.denseRange (by fun_prop)

 def extendReadout (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] Z) :
    (readoutRangeClosure L).toSubmodule →L[ℝ] Z :=
  l.extendOfNorm (readoutDenseMap L).toLinearMap

 theorem extendReadout_apply (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] Z)
    (C : ℝ) (hb : ∀ z, ‖l z‖ ≤ C * ‖L z‖) (z : X) :
    extendReadout L l (readoutDenseMap L z) = l z :=
  LinearMap.extendOfNorm_eq (readoutDenseMap_denseRange L) ⟨C,hb⟩ z

 theorem extendReadout_norm_le (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] Z)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖l z‖ ≤ C * ‖L z‖) :
    ‖extendReadout L l‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (readoutDenseMap_denseRange L) hC hb

 def rieszReadoutSource (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] ℝ) : Y :=
  ((InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm
    (extendReadout L l)).val

 theorem rieszReadoutSource_pair (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] ℝ)
    (C : ℝ) (hb : ∀ z, ‖l z‖ ≤ C * ‖L z‖) (z : X) :
    ⟪rieszReadoutSource L l,L z⟫_ℝ = l z := by
  change ⟪(InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm
      (extendReadout L l),readoutDenseMap L z⟫_ℝ = l z
  rw [InnerProductSpace.toDual_symm_apply]
  exact extendReadout_apply L l C hb z

 theorem rieszReadoutSource_norm_le (L : X →L[ℝ] Y) (l : X →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖l z‖ ≤ C * ‖L z‖) :
    ‖rieszReadoutSource L l‖ ≤ C := by
  change ‖(InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm
    (extendReadout L l)‖ ≤ C
  rw [LinearIsometryEquiv.norm_map]
  exact extendReadout_norm_le L l C hC hb

end WeightedCalderon.GreenSource

end
