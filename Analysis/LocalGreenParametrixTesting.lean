module

public import LocalGreenCutoffSourceIdentity
public import AnnularCutoffReciprocity

/-! The constructed local Green kernel gives the actual annular parametrix
testing identity. The kernel slice is proved smooth on the separated
transition window; genuine compact annular integration by parts moves
all derivatives off the arbitrary source solution. The remaining forcing
is exactly the cutoff error of the actual local Green column.
There is no Green matching or global inverse certificate premise.
New proof: Codex AI. Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ}
variable (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ω : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ω : Set (Space (m+1))))
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)
local notation "Kern" => uniformGreenKernel (m := m) Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi

 theorem uniformGreenKernel_annular_parametrix_testing
    (q : Space (m+1)) (hq : q ∈ Ω) (χ F : SmoothTest Ω)
    (hχq : χ q = 1) (hχF : ∀ x ∈ Function.support (F : Space (m+1) → ℝ), χ x = 1)
    (B U : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUΩ : U ⊆ (Ω : Set (Space (m+1)))) (hUq : ∀ x ∈ U, x ≠ q)
    (u : Space (m+1) → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Ω : Set (Space (m+1))))
    (hPDE : ∀ x ∈ tsupport (χ : Space (m+1) → ℝ),
      -(∑ i : Fin (m+1), PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x) = F x) :
    Integrable (fun x => u x * linearizedCutoffRemainder p γ a χ (fun z => Kern (q,z)) x)
      (domainMeasure Ω) ∧
    (∫ x, Kern (q,x) * F x ∂domainMeasure Ω) =
      u q + ∫ x, u x * linearizedCutoffRemainder p γ a χ (fun z => Kern (q,z)) x ∂domainMeasure Ω := by
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Kern (q,x)) U :=
    (uniformGreenKernel_smooth Ω hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨hq,hUΩ hx,(hUq x hx).symm⟩)
  have hrecip := cutoffRemainder_integral_reciprocity U hU p γ a (hγ.mono hUΩ) (ha.mono hUΩ)
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδ (halo x (hUΩ hx)))) χ
    χ.contDiff.contDiffOn χ.hasCompactSupport B hB hχone htrans u (fun x => Kern (q,x)) (hu.mono hUΩ) hG
  have hcut := uniformGreenKernel_cutoff_source_identity Ω hΩb p c C δ N hp hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi q hq χ F hχq hχF u hu hPDE
  have hzero (w : Space (m+1) → ℝ) (x : Space (m+1)) (hx : x ∉ (Ω : Set (Space (m+1)))) :
      linearizedCutoffRemainder p γ a χ w x = 0 :=
    linearizedCutoffRemainder_zero_off_support p γ a χ w x (fun hs => hx (χ.tsupport_subset hs))
  have hR1 : (∫ x, Kern (q,x) * linearizedCutoffRemainder p γ a χ u x ∂domainMeasure Ω) =
      ∫ x, Kern (q,x) * linearizedCutoffRemainder p γ a χ u x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero u x hx,mul_zero]
  have hR2 : (∫ x, u x * linearizedCutoffRemainder p γ a χ (fun z => Kern (q,z)) x ∂domainMeasure Ω) =
      ∫ x, u x * linearizedCutoffRemainder p γ a χ (fun z => Kern (q,z)) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero (fun z => Kern (q,z)) x hx,mul_zero]
  refine ⟨hrecip.2.1.restrict,?_⟩
  rw [hcut.2.2,hR1,hR2,hrecip.2.2]
  ring

end WeightedCalderon.GreenSource
end
