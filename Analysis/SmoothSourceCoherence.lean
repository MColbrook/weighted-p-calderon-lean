module

public import SuperquadraticRepresentatives
public import HomogeneousFamilyRiesz

/-! Smooth local readings of the actual weighted completion glue on
literal overlaps. The proof uses genuine Sobolev restriction, equality
on the dense ambient compact-test core and uniqueness of continuous
representatives on an open set. Riesz rows are unique from their actual
pairings against every L2 source. No gluing or kernel agreement is an
extra certificate. These are compatibility steps, not existence of a
joint Green kernel. Reuse: PDEAtlas restriction, Mathlib dense equalizers
and Hilbert Riesz; new bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem smooth_readings_eqOn_of_restrictions
    (V W : Set (Space n)) (hV : IsOpen V) (hW : IsOpen W)
    (u : H¹(V)) (v : H¹(W))
    (huv : restrictCLM (hV.inter hW).measurableSet
        (inter_subset_left : V ∩ W ⊆ V) u =
      restrictCLM (hV.inter hW).measurableSet
        (inter_subset_right : V ∩ W ⊆ W) v)
    (f g : Space n → ℝ) (hf : ContinuousOn f V) (hg : ContinuousOn g W)
    (hfu : f =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM u : Space n → ℝ))
    (hgv : g =ᵐ[SobolevSpace.domainMeasure n W]
      (wkpBaseCoordinateCLM v : Space n → ℝ)) :
    EqOn f g (V ∩ W) := by
  have hrV := restrictCLM_apply_ae (hV.inter hW).measurableSet
    (inter_subset_left : V ∩ W ⊆ V) u (baseIndex n 1)
  have hrW := restrictCLM_apply_ae (hV.inter hW).measurableSet
    (inter_subset_right : V ∩ W ⊆ W) v (baseIndex n 1)
  rw [huv] at hrV
  have hfg : f =ᵐ[SobolevSpace.domainMeasure n (V ∩ W)] g := by
    filter_upwards [hrV,hrW,ae_mono (domainMeasure_le inter_subset_left) hfu,
      ae_mono (domainMeasure_le inter_subset_right) hgv] with x hx hy hfx hgy
    exact hfx.trans (hx.symm.trans (hy.trans hgy.symm))
  exact Measure.eqOn_open_of_ae_eq hfg (hV.inter hW)
    (hf.mono inter_subset_left) (hg.mono inter_subset_right)

 theorem smooth_extensions_agree_on_overlap
    {m : ℕ} {H : Type*} [TopologicalSpace H]
    (D : SmoothBoundedDomain (m+1)) (e : SmoothTest D.carrier → H)
    (he : DenseRange e)
    (V W : Set (Space (m+1))) (hV : IsOpen V) (hW : IsOpen W)
    (I : H → H¹(V)) (J : H → H¹(W)) (hI : Continuous I) (hJ : Continuous J)
    (hi : ∀ φ, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ, J (e φ) = testRestriction D W hW φ)
    (z : H) (f g : Space (m+1) → ℝ)
    (hf : ContinuousOn f V) (hg : ContinuousOn g W)
    (hfi : f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
      (wkpBaseCoordinateCLM (I z) : Space (m+1) → ℝ))
    (hgj : g =ᵐ[SobolevSpace.domainMeasure (m+1) W]
      (wkpBaseCoordinateCLM (J z) : Space (m+1) → ℝ)) :
    EqOn f g (V ∩ W) := by
  have hrest : (fun t => restrictCLM (hV.inter hW).measurableSet
      (inter_subset_left : V ∩ W ⊆ V) (I t)) =
      (fun t => restrictCLM (hV.inter hW).measurableSet
      (inter_subset_right : V ∩ W ⊆ W) (J t)) := by
    apply he.equalizer
      ((restrictCLM (hV.inter hW).measurableSet inter_subset_left).continuous.comp hI)
      ((restrictCLM (hV.inter hW).measurableSet inter_subset_right).continuous.comp hJ)
    funext φ
    simp only [Function.comp_apply]
    rw [hi,hj,testRestriction_restrict D V (V ∩ W) hV (hV.inter hW) inter_subset_left,
      testRestriction_restrict D W (V ∩ W) hW (hV.inter hW) inter_subset_right]
  exact smooth_readings_eqOn_of_restrictions V W hV hW (I z) (J z)
    (congrFun hrest z) f g hf hg hfi hgj

 theorem riesz_row_unique
    (K : Set (Space n)) (G H : DerivLp n 2 K)
    (hpair : ∀ F : DerivLp n 2 K,
      (∫ y, G y * F y ∂SobolevSpace.domainMeasure n K) =
        ∫ y, H y * F y ∂SobolevSpace.domainMeasure n K) : G = H := by
  apply (InnerProductSpace.toDual ℝ (DerivLp n 2 K)).injective
  ext F
  change ⟪G,F⟫_ℝ = ⟪H,F⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  simpa only [Real.inner_apply,mul_comm] using hpair F

end WeightedCalderon.GreenSource

end
