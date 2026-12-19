module
public import production_contract_full.SecondVariationStatements
public import SourceExtension
/-! Nonvacuity of every localized collar-lift minimum clause.
An actual compact smooth lift supported in the given open collar is
constructed for every compact smooth localized boundary variation.
No PDE, gradient band, trace or lift certificate is an input.
Codex AI; attributed actual smooth cutoff construction reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem exists_compact_regular_collar_boundary_lift {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (eta K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
    (hEta : tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O) :
    ∃ phi : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
      tsupport phi.toFun⊆O ∧
        EqOn phi.toFun (fun x => eta x*K x)
          (frontier (D.carrier : Set (Space (m+1)))) := by
  let C := tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))
  have hC : IsCompact C :=
    eta.hasCompactSupport.of_isClosed_subset
      ((isClosed_tsupport eta.toFun).inter isClosed_frontier) inter_subset_left
  obtain ⟨rho,V,hRho,hRhoC,hRhoO,_hV,hCV,_hVO,hOne,_hRange⟩ :=
    Extension.exists_cutoff_one_near_compact C O hC hO hEta
  let f : Space (m+1) → ℝ := fun x => rho x*(eta x*K x)
  have hf : ContDiff ℝ ∞ f := hRho.mul (eta.contDiff.mul K.contDiff)
  have hfC : HasCompactSupport f := hRhoC.mul_right
  have hSupp : tsupport f⊆tsupport rho := by
    apply closure_minimal _ (isClosed_tsupport rho)
    intro x hx
    apply subset_tsupport rho
    intro hz
    apply hx
    change rho x*(eta x*K x)=0
    rw [hz,zero_mul]
  let phi : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))) :=
    ⟨f,hf,hfC,subset_univ _⟩
  refine ⟨phi,hSupp.trans hRhoO,?_⟩
  intro x hx
  change rho x*(eta x*K x)=eta x*K x
  by_cases hEtaX : x∈tsupport eta.toFun
  · rw [hOne (hCV ⟨hEtaX,hx⟩),one_mul]
  · have hz : eta x=0 := image_eq_zero_of_notMem_tsupport hEtaX
    rw [hz,zero_mul,mul_zero]

end PalomarPaper
end
