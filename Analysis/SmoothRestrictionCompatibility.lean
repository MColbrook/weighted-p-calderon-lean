module

public import SmoothTestRestriction

/-! Spatial restriction of the actual H1 graph of a genuine smooth test
is the graph of the same ambient function on the smaller open set.
Both equality and its application to continuous extensions are derived
from actual weak derivative uniqueness and density. New bridge:
Codex AI; PDEAtlas restriction and Mathlib dense
continuous equalizer proofs are reused under Apache-2.0. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ}

 theorem testRestriction_restrict (D : SmoothBoundedDomain (m + 1))
    (V W : Set (Space (m + 1))) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (φ : SmoothTest D.carrier) :
    restrictCLM hW.measurableSet hWV (testRestriction D V hV φ) =
      testRestriction D W hW φ := by
  apply wkpBaseCoordinateCLM_injective hW
  apply Lp.ext
  have hr := restrictCLM_apply_ae hW.measurableSet hWV
    (testRestriction D V hV φ) (baseIndex (m + 1) 1)
  have hb := (testRestrictionFun_base D V φ).filter_mono
    (ae_mono (Measure.restrict_mono hWV le_rfl))
  have hw := testRestrictionFun_base D W φ
  filter_upwards [hr, hb, hw] with x hx hbx hwx
  exact hx.trans (hbx.trans hwx.symm)

 theorem continuous_extensions_restrict_eq
    {H : Type*} [TopologicalSpace H]
    (D : SmoothBoundedDomain (m + 1)) (e : SmoothTest D.carrier → H) (he : DenseRange e)
    (V W : Set (Space (m + 1))) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (I : H → H¹(V)) (J : H → H¹(W)) (hI : Continuous I) (hJ : Continuous J)
    (hi : ∀ φ, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ, J (e φ) = testRestriction D W hW φ) :
    (fun z => restrictCLM hW.measurableSet hWV (I z)) = J := by
  apply he.equalizer
    ((restrictCLM hW.measurableSet hWV).continuous.comp hI) hJ
  funext φ
  simp only [Function.comp_apply, hi, hj]
  exact testRestriction_restrict D V W hV hW hWV φ

end WeightedCalderon.SuperquadraticSource

end
