module
public import ActualSharpScaledClassicalRepresentatives
public import ActualInteriorScaledSobolevEmbedding
public import ActualCommonSobolevScaledOperator
public import PDE.Spaces.Sobolev.Extension.HigherOrder.Cutoff
/-! A SAME global C2 reading of every local rough Hk state on a
precompact window has the sharp h^(-n/2) value and h*first-derivative
bounds. The reading is constructed by genuine cutoff extension and
chosen before h. This is the precise local tool for manuscript D145,
without a full-boundary Sobolev-extension certificate.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization
open WeightedCalderon.Semiclassical WeightedCalderon.Nonlinear
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_sharp_local_scaled_C2_reading
    {n k : ℕ} [NeZero n] {Ω V : Set (ℝ^n)}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    (hk : (n:ℝ)<2*(k:ℝ)) (hm : 3+n/2 ≤ k+1) :
    ∃ C : ℝ,0<C ∧ ∀ U : WkpSpaceOn n (k+1) 2 Ω,
      ∃ f : (ℝ^n)→ℝ,ContDiff ℝ 2 f ∧
        f=ᵐ[domainMeasure n V] baseRepresentative U ∧
        ∀ h : ℝ,0<h → h ≤ 1 → ∀ x : ℝ^n,
          |f x| ≤ C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U ∧
          ∀ i : Fin n,h*|PDE.partialDeriv i f x| ≤
            C*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U := by
  obtain ⟨psi,hSupp,hOne,_,_⟩ :=
    TestFunction.exists_eq_one_on_compact hΩ hVc hVΩ
  let T0 := cutoffExtendLp (n:=n) (p:=2) (S:=Ω) (T:=univ) hΩ.measurableSet psi
  let E := fun j : Fin ((k+1)+1) =>
    SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM
      (n:=n) (k:=j.val) (p:=2) hΩ isOpen_univ (subset_univ Ω) psi hSupp
  have hBase : ∀ j,wkpBaseCoordinateCLM.comp (E j)=T0.comp wkpBaseCoordinateCLM := by
    intro j
    apply ContinuousLinearMap.ext
    intro F
    exact SobolevSpace.Extension.HigherOrder.cutoffExtensionCLM_base
      hΩ isOpen_univ (subset_univ Ω) psi hSupp F
  obtain ⟨CE,hCE,hEBound⟩ :=
    exists_actual_common_Sobolev_uniform_scaled_bound isOpen_univ T0 E hBase
  obtain ⟨CF,hCF,hFReader⟩ :=
    exists_actual_uniform_sharp_scaled_C2_representatives hk hm
  refine ⟨CF*CE,mul_pos hCF hCE,?_⟩
  intro U
  let W := E ⟨k+1,Nat.lt_succ_self _⟩ U
  obtain ⟨f,hf,hFW,hFBound⟩ := hFReader W
  have hAgree : baseRepresentative W=ᵐ[domainMeasure n V] baseRepresentative U :=
    actual_cutoff_extension_coordinate_agreement hΩ hV
      (fun x hx => hVΩ (subset_closure hx)) psi hSupp
      (fun x hx => hOne x (subset_closure hx)) U (baseIndex n (k+1))
  have hfV : f=ᵐ[domainMeasure n V] baseRepresentative W := ae_restrict_of_ae hFW
  refine ⟨f,hf,hfV.trans hAgree,?_⟩
  intro h hh hh1 x
  have hWBound : scaledHilbertNorm h W ≤ CE*localScaledHilbertNorm h U :=
    hEBound h hh.le hh1 U
  have hBudget : CF*h^(-(n:ℝ)/2)*scaledHilbertNorm h W ≤
      (CF*CE)*h^(-(n:ℝ)/2)*localScaledHilbertNorm h U :=
    (mul_le_mul_of_nonneg_left hWBound
      (mul_nonneg hCF.le (Real.rpow_nonneg hh.le _))).trans_eq (by ring)
  exact ⟨((hFBound h hh x).1).trans hBudget,
    fun i => ((hFBound h hh x).2 i).trans hBudget⟩

end WeightedCalderon.Friedrichs
end
