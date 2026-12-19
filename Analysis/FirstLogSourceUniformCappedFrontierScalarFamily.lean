module
public import FirstLogSmoothDomainWholeFrontierScalarExtension
public import FirstLogUniformGlobalCappedGradient
public import FirstLogGlobalCappedC1HolderRepresentative
public import GradientMoserExponent

/-! FIRST-log uniform SOURCE-ONLY family: common H/E/N and ONE ambient scalar collar window/exponent/global derivative bounds BEFORE EVERY smooth compact b, only physical-domain J0/J1. Actual normal geometry/finite scalar partition/common cap all CONSTRUCTED. Attributed original proof; Codex AI. A SOURCE-ONLY capped Dirichlet family has ONE actual ambient scalar C1/Holder
extension near the ENTIRE frontier for every regularization, with a COMMON
window, exponent, global derivative bound and Holder constant. The genuine
datum graph, weak solutions, energy and GLOBAL GRADIENT CAP are constructed
from the accepted source-only variational/exterior-Moser proofs. A true global
interior C1 representative is also constructed from the actual weak PDE.
No atlas, cutoff, normal geometry, cap, continuity, Holder, scalar extension,
finite cover or iteration certificate is supplied.
The original uncapped limit and uniformity across coefficient families remain
separate. Codex AI; actual source-global Moser,
variational, compact-log and interior/boundary scalar proofs are attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_capped_whole_frontier_scalar_family
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1 < p)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (J0 J1 : ℝ) (hJ0 : 0≤J0) (hJ1 : 0≤J1) :
    ∃ (H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
      (E N : ℝ) (V : Set (Space (m+1))) (a A B : ℝ≥0),
      0 ≤ E ∧ 0 < N ∧
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f0 ∧
      (wkpGradientCLM H : Space (m+1) → Space (m+1))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] gradient f0 ∧
      IsOpen V ∧ frontier (D.carrier : Set (Space (m+1))) ⊆ V ∧ 0 < a ∧ a < 1 ∧
      ∀ (b : Space (m+1) → ℝ),ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x∈D.carrier,|b x|≤J0) → (∀ x∈D.carrier,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∃ (U : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
        (v : Space (m+1) → ℝ) (Gc : Space (m+1) → Space (m+1))
        (F : Space (m+1) → ℝ),
        U-H ∈ wkp0SubmoduleOn ∧
        (∀ w : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
          Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w)
            (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
          (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x
            ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) = 0) ∧
        Integrable (nativeCappedRelativeSize p ε L U)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedRelativeSize p ε L U x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ≤ E ∧
        (∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
          ‖wkpGradientCLM U x‖ ≤ N) ∧
        ContDiffOn ℝ 1 v (D.carrier : Set (Space (m+1))) ∧
        ContinuousOn Gc (D.carrier : Set (Space (m+1))) ∧
        v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          wkpGradientCLM U ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))),HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))),‖Gc x‖ ≤ N) ∧
        ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
        (∀ x,‖fderiv ℝ F x‖ ≤ B) ∧
        EqOn F v ((D.carrier : Set (Space (m+1))) ∩ V) ∧
        EqOn F f0 (frontier (D.carrier : Set (Space (m+1)))) := by
  classical
  obtain ⟨H,E,N,hE,hN,hHBase,hHGrad,hFamily⟩ :=
    WeightedCalderon.Extension.exists_first_log_uniform_global_capped_gradient
      D hn p hp f0 hf0 J0 J1 hJ0 hJ1
  obtain ⟨q,hq2,hq⟩ := exists_gradient_moser_sobolev_exponent (m+1) (by omega)
  have hqtop : q ≠ ⊤ := ne_of_lt (hq.trans_lt ENNReal.coe_lt_top)
  obtain ⟨V,a,A,B,hV,hFrontier,ha,ha1,hBoundary⟩ :=
    exists_first_log_uniform_smooth_domain_whole_frontier_scalar_extension
      D p (1/4) hp (by norm_num) (by norm_num) f0 J0 J1 hJ1 hf0
      N hN.le E hE hq2 hqtop hq
      (k0 := 1/2) (k1 := 3/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R0,Ci,ai,hR0,hR01,hCi,hai,hai1,hInterior⟩ :=
    exists_first_log_uniform_global_capped_C1_local_holder_representative
      p N J0 J1 hp hN.le hJ1 hq2 hq
  refine ⟨H,E,N,V,a,A,B,hE,hN,hHBase,hHGrad,hV,hFrontier,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL
  obtain ⟨U,hTrace,hWeak,hInt,hEnergy,hCap⟩ :=
    hFamily b hb hbc hb0 hb1 ε hε hε1 L hL
  obtain ⟨v,Gc,hvCont,hGc,hv,hva,hGa,hDv,hGcCap,hLocal⟩ :=
    hInterior D.carrier.isOpen D.bounded b hb hbc hb0 hb1
      ε L hε hε1 hL U hWeak hCap
  obtain ⟨F,hFC,hFc,hFH,hFB,hFv,hF0⟩ :=
    hBoundary b hb hbc hb0 hb1 ε L hε hε1 hL U H hHBase hTrace hWeak hEnergy hCap
      v hvCont hva
  exact ⟨U,v,Gc,F,hTrace,hWeak,hInt,hEnergy,hCap,hv,hGc,hva,hGa,hDv,hGcCap,
    hFC,hFc,hFH,hFB,hFv,hF0⟩

end WeightedCalderon.CriticalRegularity
