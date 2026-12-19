module
public import OperationalAtlasFrontierCover
public import FirstLogSourceConstructedNormalPhysicalBoundaryExtension

/-! First-log uniform family, constants before EVERY b and only physical-domain first jets, attributed original proof by Codex AI. On a genuine smooth bounded source domain, EVERY actual boundary point has
an actual physical ambient scalar C1/Holder patch for the capped weighted weak
PDE. The starting atlas, its active chart, the true normal chart, global smooth
total representatives, ALL-face orthogonality, source cutoffs and compact core
are ALL CONSTRUCTED. No atlas, jet, normal geometry or patch certificate is
supplied. The same scalar works for EVERY continuous representative of the
same weak solution, by genuine open AE uniqueness. All patch constants precede
all states and representatives. Actual cap/energy/global-gradient and fixed
background inputs remain; finite whole-frontier assembly and uncapped/family
limits are separate. Codex AI; attributed proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_smooth_domain_boundary_scalar_patches
    {m : ℕ} [Fact (0 < m+1)]
    (D : WeightedCalderon.WeakProblem.SmoothBoundedDomain (m+1))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (hf0 : ContDiff ℝ ∞ f0)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q) (hqtop : q≠⊤)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θpde<k0) (hkk : k0<k1) (hk1 : k1<1)
    : ∀ P ∈ frontier (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))),
      ∃ (δ : ℝ) (aHolder Cphys Mphys Nphys : ℝ≥0),
      0 < δ ∧ 0 < aHolder ∧ aHolder < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈(D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))),|b x|≤J0) →
      (∀ x∈(D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))),‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))))=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))))≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))),‖wkpGradientCLM U x‖≤Ncap) →
      ∀ v0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContinuousOn v0 (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))) →
        v0 =ᵐ[domainMeasure (m+1) (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))] wkpBaseCoordinateCLM U →
        ∃ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
          ContDiff ℝ 1 F ∧
          HolderOnWith Cphys aHolder (fderiv ℝ F)
            (closedBall P δ) ∧
          (∀ x ∈ closedBall P δ,
            ‖F x‖ ≤ Mphys) ∧
          (∀ x ∈ closedBall P δ,
            ‖fderiv ℝ F x‖ ≤ Nphys) ∧
          EqOn F v0
            (closedBall P δ ∩ (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))) ∧
          EqOn F f0
            (closedBall P δ ∩ frontier (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))) := by
  classical
  intro P hPb
  obtain ⟨A0,hEg,hEgi⟩ := WeightedCalderon.GreenSource.exists_smooth_physical_boundary_atlas D
  obtain ⟨i,hPi⟩ := actual_operational_atlas_frontier_covered_by_chart_sources A0 P hPb
  obtain ⟨δ,aHolder,Cphys,Mphys,Nphys,hδ,ha,ha1,hStates⟩ :=
    exists_first_log_uniform_source_constructed_normal_physical_boundary_extension
      A0 D.bounded D.nonempty i (hEg i) (hEgi i)
      p θpde hp hθpde hθpde1 f0 J0 J1 hJ1 hf0
      Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 P hPi hPb
  refine ⟨δ,aHolder,Cphys,Mphys,Nphys,hδ,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal v0 hv0 hv0AE
  obtain ⟨v,Gc,hv,hGc,hva,hGa,hDv,F,hFC,hFH,hFM,hFN,hFΩ,hFfrontier⟩ :=
    hStates b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal
  have hAE : v =ᵐ[volume.restrict (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))] v0 :=
    hva.trans hv0AE.symm
  have hEq : EqOn v v0 (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hAE D.carrier.isOpen hv.continuousOn hv0
  refine ⟨F,hFC,hFH,hFM,hFN,?_,hFfrontier⟩
  intro x hx
  exact (hFΩ hx).trans (hEq hx.2)

end WeightedCalderon.CriticalRegularity
