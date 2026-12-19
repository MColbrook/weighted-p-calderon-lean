module

public import GreenAnnularCorrectionSmooth
public import UniformGreenRepresentation

/-! A literal smooth compact cutoff product and cutoff forcing, followed
by the actual localized Green source identity for the constructed unshifted
local DJ inverse. All compactness and forcing integrability are proved.
The point-source law is instantiated from its checked raw construction,
not supplied as a Green certificate. This is the first actual parametrix
testing identity; the later annular integration by parts and global inverse
matching remain separate. Dimension two and all real p>1 are retained.
New proof: Codex AI. Reuses Mathlib, the attributed
local Green construction and the genuine compact forcing foundations. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Topology

variable {n : ℕ}

 def cutoffProductSmoothTest (Ω : TopologicalSpace.Opens (Space n)) (χ : SmoothTest Ω)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space n))) : SmoothTest Ω := by
  have hfull := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    (Ω : Set (Space n)) (tsupport (χ : Space n → ℝ)) Ω.isOpen χ.hasCompactSupport χ.tsupport_subset
    (fun x => χ x * u x) (χ.contDiff.contDiffOn.mul hu)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  exact ⟨(fun x => χ x * u x),hfull.1,hfull.2,tsupport_mul_subset_left.trans χ.tsupport_subset⟩

 theorem cutoffProductSmoothTest_apply (Ω : TopologicalSpace.Opens (Space n)) (χ : SmoothTest Ω)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space n))) (x : Space n) :
    cutoffProductSmoothTest Ω χ u hu x = χ x * u x := rfl

 def cutoffRemainderSmoothTest (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space n)))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space n)))
    (hne : ∀ x ∈ Ω, a x ≠ 0) (χ : SmoothTest Ω)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space n))) : SmoothTest Ω := by
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Space n × Space n => u z.1)
      ((Ω : Set (Space n)) ×ˢ (univ : Set (Space n))) :=
    hu.comp contDiffOn_fst (fun _ hz => hz.1)
  have h := cutoffRemainder_source_smooth_compact (Ω : Set (Space n)) Ω univ Ω.isOpen isOpen_univ
    p γ a hγ ha hne χ χ.contDiff.contDiffOn χ.hasCompactSupport ∅ isOpen_empty
    (fun _ hx => False.elim hx) (by simpa only [sdiff_empty] using χ.tsupport_subset)
    (subset_refl _) (fun z : Space n × Space n => u z.1) hL 0 (mem_univ _)
  exact ⟨linearizedCutoffRemainder p γ a χ u,h.1,h.2.1,h.2.2⟩

 theorem cutoffRemainderSmoothTest_apply (Ω : TopologicalSpace.Opens (Space n)) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space n)))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space n)))
    (hne : ∀ x ∈ Ω, a x ≠ 0) (χ : SmoothTest Ω)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space n))) (x : Space n) :
    cutoffRemainderSmoothTest Ω p γ a hγ ha hne χ u hu x = linearizedCutoffRemainder p γ a χ u x := rfl

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "Kern" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
local notation "noncritical" => (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x hx)))

 theorem uniformGreenKernel_cutoff_source_identity
    (q : Space (m+1)) (hq : q ∈ Ω) (χ F : SmoothTest Ω)
    (hχq : χ q = 1) (hχF : ∀ x ∈ Function.support (F : Space (m+1) → ℝ), χ x = 1)
    (u : Space (m+1) → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space (m+1))))
    (hPDE : ∀ x ∈ tsupport (χ : Space (m+1) → ℝ),
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x) = F x) :
    Integrable (fun x => Kern (q,x) * F x) (domainMeasure Ω) ∧
    Integrable (fun x => Kern (q,x) * linearizedCutoffRemainder p γ a χ u x) (domainMeasure Ω) ∧
    (∫ x, Kern (q,x) * F x ∂domainMeasure Ω) =
      u q - ∫ x, Kern (q,x) * linearizedCutoffRemainder p γ a χ u x ∂domainMeasure Ω := by
  let ψ := cutoffProductSmoothTest Ω χ u hu
  let φ : TestFunctionOn (m+1) (Ω : Set (Space (m+1))) :=
    ⟨⟨(ψ : Space (m+1) → ℝ),ψ.contDiff,ψ.hasCompactSupport,subset_univ _⟩,ψ.tsupport_subset⟩
  let E := cutoffRemainderSmoothTest Ω p γ a hγ ha noncritical χ u hu
  have hF := (uniformGreenKernel_smooth_source_representation Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq F).1
  have hE := (uniformGreenKernel_smooth_source_representation Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq E).1
  have hLaw := (uniformGreenKernel_point_source_rows Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq φ).2
  have hformula (x : Space (m+1)) (hx : x ∈ Ω) :
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) =
        F x + linearizedCutoffRemainder p γ a χ u x := by
    have h := negative_linearizedDivergence_mul Ω Ω.isOpen p γ a hγ ha noncritical χ u χ.contDiff.contDiffOn hu x hx
    have hχLu : χ x * (-(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) = χ x * F x := by
      by_cases hs : x ∈ tsupport (χ : Space (m+1) → ℝ)
      · rw [hPDE x hs]
      · rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,zero_mul]
    have hχf : χ x * F x = F x := by
      by_cases hs : x ∈ Function.support (F : Space (m+1) → ℝ)
      · rw [hχF x hs,one_mul]
      · rw [Function.notMem_support.mp hs,mul_zero]
    exact h.trans (by rw [hχLu,hχf])
  have hEq : (∫ x, Kern (q,x) * (-(∑ i : Fin (m+1), PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x)) ∂domainMeasure Ω) =
      (∫ x, Kern (q,x) * F x ∂domainMeasure Ω) +
      ∫ x, Kern (q,x) * linearizedCutoffRemainder p γ a χ u x ∂domainMeasure Ω := by
    calc
      _ = ∫ x, (Kern (q,x) * F x + Kern (q,x) * linearizedCutoffRemainder p γ a χ u x) ∂domainMeasure Ω := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [hformula x hx,mul_add]
      _ = _ := integral_add hF hE
  rw [hEq] at hLaw
  change (∫ x, Kern (q,x) * F x ∂domainMeasure Ω) +
    (∫ x, Kern (q,x) * linearizedCutoffRemainder p γ a χ u x ∂domainMeasure Ω) = χ q * u q at hLaw
  rw [hχq,one_mul] at hLaw
  exact ⟨hF,hE,by linarith⟩

end WeightedCalderon.GreenSource
end
