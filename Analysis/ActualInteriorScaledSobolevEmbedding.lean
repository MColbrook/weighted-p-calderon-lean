module
public import ActualScaledSobolevEmbedding
public import LocalSemiclassicalHilbert
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
/-! Actual sharp scaled Sobolev embedding on ANY precompact interior
subroom, with no boundary condition or supplied extension. A true
compact cutoff constructs the global native graph; weak uniqueness
retains ALL original rows on the inner room. This is an interior
source result, not the still-separate full smooth-U extension theorem.
Codex AI; existing attributed cutoff/weak
Sobolev constructions and the sharp whole-space estimate are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_cutoff_extension_coordinate_agreement {n m : ℕ}
    {Ω V : Set (ℝ^n)} (hΩ : IsOpen Ω) (hV : IsOpen V) (hVΩ : V⊆Ω)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun⊆Ω) (hOne : ∀ x∈V,ψ.toFun x=1)
    (U : WkpSpaceOn n m 2 Ω) (α : DerivIndex n m) :
    (wkpCoordinateCLM α (extendByCutoff hΩ (subset_univ Ω) ψ hψ U) : ℝ^n→ℝ)
      =ᵐ[domainMeasure n V] (wkpCoordinateCLM α U : ℝ^n→ℝ) := by
  let W := extendByCutoff hΩ (subset_univ Ω) ψ hψ U
  have hState : restrictCLM hV.measurableSet (subset_univ V) W=
      restrictCLM hV.measurableSet hVΩ U := by
    apply wkpBaseCoordinateCLM_injective hV
    rw [wkpBaseCoordinateCLM_restrictCLM,wkpBaseCoordinateCLM_restrictCLM]
    exact localForcingCutoff_base_eq hΩ hV.measurableSet hVΩ ψ hψ hOne U
  have hRow : restrictDerivLp (subset_univ V) (wkpCoordinateCLM α W)=
      restrictDerivLp hVΩ (wkpCoordinateCLM α U) :=
    congrArg (wkpCoordinateCLM α) hState
  filter_upwards [restrictDerivLp_apply_ae (subset_univ V) (wkpCoordinateCLM α W),
    restrictDerivLp_apply_ae hVΩ (wkpCoordinateCLM α U)] with x hx hy
  change wkpCoordinateCLM α W x=wkpCoordinateCLM α U x
  rw [←hx,←hy,hRow]

theorem exists_actual_interior_scaled_derivative_embedding
    {n m j : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V⊆Ω) (hOrder : (n:ℝ)/2+(j:ℝ)< m) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h → h ≤ 1 → ∀ U : WkpSpaceOn n m 2 Ω,
      ∀ α : DerivIndex n m,α.toList.length ≤ j →
        ∀ᵐ x ∂domainMeasure n V,
          h^α.toList.length*|wkpCoordinateCLM α U x| ≤ 
            C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U := by
  obtain ⟨ψ,hψ,hOne,_,_⟩ :=
    TestFunction.exists_eq_one_on_compact hΩ hVc hVΩ
  obtain ⟨C0,hC0,hWhole⟩ :=
    WeightedCalderon.Semiclassical.exists_actual_whole_scaled_derivative_embedding hOrder
  have hCard : 0<(Fintype.card (DerivIndex n m):ℝ) := by
    have : Nonempty (DerivIndex n m) := ⟨baseIndex n m⟩
    exact_mod_cast Fintype.card_pos
  let K := cutoffForcingScaledConstant n m ψ
  let B : ℝ := (|K|+1)*(Fintype.card (DerivIndex n m):ℝ)
  have hB : 0<B := mul_pos (by positivity) hCard
  refine ⟨C0*B,mul_pos hC0 hB,?_⟩
  intro h hh hh1 U α hα
  let W : WkpSpaceOn n m 2 univ :=
    extendByCutoff hΩ (subset_univ Ω) ψ hψ U
  have hNorm : WeightedCalderon.Semiclassical.scaledHilbertNorm h W ≤ 
      B*localScaledHilbertNorm h U := by
    change localScaledHilbertNorm h W ≤ _
    calc
      _ ≤ scaledGraphSum h W := (localScaledHilbertNorm_compare_sum hh.le W).1
      _ ≤ K*scaledGraphSum h U := scaled_extendByCutoff_le hΩ h hh.le hh1 ψ hψ U
      _ ≤ (|K|+1)*scaledGraphSum h U := mul_le_mul_of_nonneg_right
        ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
        (scaledGraphSum_nonneg hh.le U)
      _ ≤ (|K|+1)*((Fintype.card (DerivIndex n m):ℝ)*localScaledHilbertNorm h U) :=
        mul_le_mul_of_nonneg_left (localScaledHilbertNorm_compare_sum hh.le U).2 (by positivity)
      _=_ := by dsimp [B]; ring
  have hBound := hWhole h hh W α hα
  have hAgree := actual_cutoff_extension_coordinate_agreement
    hΩ hV ((subset_closure (s:=V)).trans hVΩ) ψ hψ
    (fun x hx => hOne x (subset_closure hx)) U α
  filter_upwards [ae_restrict_of_ae (s:=V) hBound,hAgree] with x hx hy
  rw [hy] at hx
  exact hx.trans ((mul_le_mul_of_nonneg_left hNorm
    (mul_nonneg hC0.le (Real.rpow_nonneg hh.le _))).trans_eq (by ring))

end WeightedCalderon.Friedrichs
end
