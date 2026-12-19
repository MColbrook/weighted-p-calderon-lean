module
public import ActualJointFluxDerivativeHolder
public import Mathlib.Analysis.Calculus.Gradient.Basic
/-! The actual first jet of a C1 scalar with Holder derivative remains Holder
after a smooth chart, smooth datum subtraction and smooth multiplication.
A smooth map of the genuine value/derivative jet proves the estimate; no second
derivative of the unknown is used. The gradient estimate uses the actual Riesz
isometry. Attributed PDEAtlas compact Holder composition, Mathlib calculus and
project Holder norm constructor reused; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric PDE.Elliptic.Regularity.Schauder
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

private theorem holder_pair_same_exponent
    {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S : Set X} {f : X → E} {g : X → F} {Cf Cg β : ℝ≥0}
    (hf : HolderOnWith Cf β f S) (hg : HolderOnWith Cg β g S) :
    HolderOnWith (Cf+Cg) β (fun x => (f x,g x)) S := by
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  change max ‖f x-f y‖ ‖g x-g y‖ ≤ _
  have hp : 0 ≤ dist x y^(β : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hf' : ‖f x-f y‖ ≤ (Cf : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le hx hy
  have hg' : ‖g x-g y‖ ≤ (Cg : ℝ)*dist x y^(β : ℝ) := by
    simpa only [dist_eq_norm] using hg.dist_le hx hy
  apply max_le
  · exact hf'.trans (mul_le_mul_of_nonneg_right
      (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_right Cg.coe_nonneg) hp)
  · exact hg'.trans (mul_le_mul_of_nonneg_right
      (by simp only [NNReal.coe_add]; exact le_add_of_nonneg_left Cf.coe_nonneg) hp)

theorem exists_actual_compact_first_jet_holder_under_smooth_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 1 u) (Cu β : ℝ≥0)
    (hβ1 : β ≤ 1) (hDu : HolderWith Cu β (fderiv ℝ u))
    (g : E → F) (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsCompact S) (hConv : Convex ℝ S) :
    ∃ C : ℝ≥0,HolderOnWith C β (fun x => (u (g x),fderiv ℝ u (g x))) S := by
  obtain ⟨L,hLip⟩ := (hg.of_le (by simp) : ContDiff ℝ 1 g).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hConv hS
  have hD : HolderOnWith (Cu*L^(β : ℝ)) β (fun x => fderiv ℝ u (g x)) S := by
    simpa only [one_mul,mul_one,Function.comp_def] using hDu.comp_holderOnWith hLip.holderOnWith
  obtain ⟨C0,hValue⟩ := exists_holderOnWith_of_contDiffOn hS hConv
    ((hu.comp (hg.of_le (by simp))).contDiffOn) hβ1
  exact ⟨C0+Cu*L^(β : ℝ),holder_pair_same_exponent hValue hD⟩

theorem exists_actual_compact_shifted_pullback_gradient_holder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) (hu : ContDiff ℝ 1 u) (Cu β : ℝ≥0)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hDu : HolderWith Cu β (fderiv ℝ u))
    (g : E → E) (hg : ContDiff ℝ ∞ g)
    (η f0 : E → ℝ) (hη : ContDiff ℝ ∞ η) (hf0 : ContDiff ℝ ∞ f0)
    {S : Set E} (hS : IsCompact S) (hConv : Convex ℝ S) :
    ∃ C : ℝ≥0,HolderOnWith C β
      (gradient (fun x => η x*(u (g x)-f0 (g x)))) S := by
  let V := fun x => (u (g x),fderiv ℝ u (g x))
  obtain ⟨CV,hV⟩ := exists_actual_compact_first_jet_holder_under_smooth_pullback
    u hu Cu β hβ1 hDu g hg hS hConv
  obtain ⟨CZ,hZ⟩ := exists_actual_joint_position_holder_on_compact hS hConv V CV β hβ1 hV
  let Z := fun x => (x,V x)
  let H (p : E × (ℝ × (E →L[ℝ] ℝ))) : E →L[ℝ] ℝ :=
    η p.1 • ((p.2.2-fderiv ℝ f0 (g p.1)).comp (fderiv ℝ g p.1))+
      (p.2.1-f0 (g p.1)) • fderiv ℝ η p.1
  have hDg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hDη : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  have hDf0 : ContDiff ℝ ∞ (fderiv ℝ f0) := hf0.fderiv_right (by simp)
  have hH : ContDiff ℝ 1 H := by
    have hP : ContDiff ℝ 1 (fun p : E × (ℝ × (E →L[ℝ] ℝ)) => p.1) := contDiff_fst
    have hV0 : ContDiff ℝ 1 (fun p : E × (ℝ × (E →L[ℝ] ℝ)) => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hD0 : ContDiff ℝ 1 (fun p : E × (ℝ × (E →L[ℝ] ℝ)) => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hGP := (hg.of_le (by simp) : ContDiff ℝ 1 g).comp hP
    have hL := hD0.sub ((hDf0.of_le (by simp) : ContDiff ℝ 1 (fderiv ℝ f0)).comp hGP)
    have hR := (hDg.of_le (by simp) : ContDiff ℝ 1 (fderiv ℝ g)).comp hP
    have hEta := (hη.of_le (by simp) : ContDiff ℝ 1 η).comp hP
    have hScalar := hV0.sub ((hf0.of_le (by simp) : ContDiff ℝ 1 f0).comp hGP)
    have hDeta := (hDη.of_le (by simp) : ContDiff ℝ 1 (fderiv ℝ η)).comp hP
    exact (hEta.smul (hL.clm_comp hR)).add (hScalar.smul hDeta)
  obtain ⟨C,hComp⟩ := exists_holderOnWith_comp_of_contDiff hS
    (hZ.continuousOn hβ0) hZ hH
  let w := fun x => η x*(u (g x)-f0 (g x))
  have hJet : ∀ x,fderiv ℝ w x=H (Z x) := by
    intro x
    have hInner : HasFDerivAt (fun y => u (g y)-f0 (g y))
        ((fderiv ℝ u (g x)-fderiv ℝ f0 (g x)).comp (fderiv ℝ g x)) x := by
      exact (((hu.differentiable (by simp) (g x)).hasFDerivAt).sub
        ((hf0.differentiable (by simp) (g x)).hasFDerivAt)).comp x
          ((hg.differentiable (by simp) x).hasFDerivAt)
    dsimp only [w,H,Z,V]
    rw [fderiv_fun_mul (hη.differentiable (by simp) x) hInner.differentiableAt,
      hInner.fderiv]
  refine ⟨C,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x)-
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w y)‖ ≤ _
  rw [← map_sub,(InnerProductSpace.toDual ℝ E).symm.norm_map,hJet x,hJet y]
  simpa only [Function.comp_def,dist_eq_norm] using hComp.dist_le hx hy

end WeightedCalderon.CriticalRegularity
