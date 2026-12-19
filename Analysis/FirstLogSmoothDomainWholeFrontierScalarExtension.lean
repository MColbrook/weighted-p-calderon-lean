module
public import FirstLogSmoothDomainBoundaryScalarPatches
public import UniformCompactScalarPatchAssembly

/-! First-log uniform family, ONE actual compact ambient scalar and COMMON frontier window/exponent/bounds BEFORE EVERY coefficient. The private state records ONLY actual weak PDE and domain-only first-log budgets; no desired regularity certificate. Codex AI adapts the attributed original scalar partition proof. The original weighted capped weak PDE gives ONE compact ambient scalar
C1 function near the ENTIRE actual smooth frontier, with a global Holder
bound and uniform global norm bound for its ACTUAL Frechet derivative.
The real finite cover, common exponent, cutoffs and scalar assembly are
constructed before all regularizations/states/representatives. No local
boundary regularity or finite assembly certificate is supplied.
A genuine continuous representative of the SAME weak base is retained here
and is separately constructible from the actual interior PDE endpoint.
Actual fixed-background cap/energy inputs remain; uncapped/family results
are separate. Codex AI; attributed proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

/- This private record contains literal weak-state hypotheses and actual
continuous AE base data only. It contains NO desired boundary modulus,
derivative, trace, extension or finite-cover assertion. -/
private structure FirstLogCappedBoundaryPatchState (m : ℕ) [Fact (0 < m+1)]
    (Ω : Set (EuclideanSpace ℝ (Fin (m+1)))) (p : ℝ)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (J0 J1 Ncap E0 : ℝ) where
  b : EuclideanSpace ℝ (Fin (m+1)) → ℝ
  log_smooth : ContDiff ℝ ∞ b
  log_compact : HasCompactSupport b
  log_zero : ∀ x∈Ω,|b x|≤J0
  log_first : ∀ x∈Ω,‖gradient b x‖≤J1
  eps : ℝ
  upper : ℝ
  eps_pos : 0 < eps
  eps_le_one : eps ≤ 1
  upper_ge_one : 1 ≤ upper
  U : WkpSpaceOn (m+1) 1 2 Ω
  G : WkpSpaceOn (m+1) 1 2 Ω
  datum_ae : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    =ᵐ[domainMeasure (m+1) Ω] f0
  trace : U-G ∈ wkp0SubmoduleOn
  weak : ∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
    Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) eps upper U w) (domainMeasure (m+1) Ω) ∧
    (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) eps upper U w x ∂domainMeasure (m+1) Ω) = 0
  energy : (∫ x,nativeCappedRelativeSize p eps upper U x ∂domainMeasure (m+1) Ω) ≤ E0
  cap : ∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖ ≤ Ncap
  v : EuclideanSpace ℝ (Fin (m+1)) → ℝ
  continuous : ContinuousOn v Ω
  base_ae : v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U

theorem exists_first_log_uniform_smooth_domain_whole_frontier_scalar_extension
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
    : ∃ (V : Set (EuclideanSpace ℝ (Fin (m+1)))) (a A B : ℝ≥0),
      IsOpen V ∧ frontier (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ V ∧ 0 < a ∧ a < 1 ∧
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
          ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ HolderWith A a (fderiv ℝ F) ∧
          (∀ x,‖fderiv ℝ F x‖ ≤ B) ∧
          EqOn F v0 ((D.carrier : Set (EuclideanSpace ℝ (Fin (m+1)))) ∩ V) ∧ EqOn F f0 (frontier (D.carrier : Set (EuclideanSpace ℝ (Fin (m+1))))) := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin (m+1))) := D.carrier
  let T := FirstLogCappedBoundaryPatchState m Ω p f0 J0 J1 Ncap E0
  let target : T → EuclideanSpace ℝ (Fin (m+1)) → ℝ :=
    fun t x => if x ∈ Ω then t.v x else f0 x
  have hPatches := exists_first_log_uniform_smooth_domain_boundary_scalar_patches
    D p θpde hp hθpde hθpde1 f0 J0 J1 hJ1 hf0 Ncap hNcap E0 hE0
    hq2 hqtop hq hθk hkk hk1
  have hLocal : ∀ P ∈ frontier Ω,∃ (r : ℝ) (a C M N : ℝ≥0),
      0 < r ∧ 0 < a ∧ a < 1 ∧
      ∀ t : T,∃ f : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContDiff ℝ 1 f ∧ HolderOnWith C a (fderiv ℝ f) (closedBall P r) ∧
        (∀ x ∈ closedBall P r,‖f x‖ ≤ M) ∧
        (∀ x ∈ closedBall P r,‖fderiv ℝ f x‖ ≤ N) ∧
        EqOn f (target t) (closure Ω ∩ closedBall P r) := by
    intro P hP
    obtain ⟨r,a,C,M,N,hr,ha,ha1,hPatch⟩ := hPatches P hP
    refine ⟨r,a,C,M,N,hr,ha,ha1,?_⟩
    intro t
    obtain ⟨f,hf,hH,hM,hN,hInside,hFace⟩ :=
      hPatch t.b t.log_smooth t.log_compact t.log_zero t.log_first t.eps t.upper t.eps_pos t.eps_le_one t.upper_ge_one
        t.U t.G t.datum_ae t.trace t.weak t.energy t.cap t.v t.continuous t.base_ae
    refine ⟨f,hf,hH,hM,hN,?_⟩
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · simpa only [target,if_pos hxΩ] using hInside ⟨hx.2,hxΩ⟩
    · have hxFrontier : x ∈ frontier Ω := by
        refine ⟨hx.1,?_⟩
        simpa only [Ω,D.carrier.isOpen.interior_eq] using hxΩ
      simpa only [target,if_neg hxΩ] using hFace ⟨hx.2,hxFrontier⟩
  have hFrontierCompact : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  obtain ⟨V,a,A,B,hV,hCover,ha,ha1,hAll⟩ :=
    exists_uniform_actual_compact_scalar_extension_of_local_patches
      (frontier Ω) (closure Ω) hFrontierCompact isClosed_closure target hLocal
  refine ⟨V,a,A,B,hV,hCover,ha,ha1,?_⟩
  intro b hb hbc hb0 hb1 ε L hε hε1 hL U G hG htrace hWeak hEnergy hGlobal v0 hv0 hv0AE
  let t : T := ⟨b,hb,hbc,hb0,hb1,ε,L,hε,hε1,hL,U,G,hG,htrace,hWeak,hEnergy,hGlobal,v0,hv0,hv0AE⟩
  obtain ⟨F,hFC,hFc,hFH,hFB,hEq⟩ := hAll t
  refine ⟨F,hFC,hFc,hFH,hFB,?_,?_⟩
  · intro x hx
    have he := hEq ⟨subset_closure hx.1,hx.2⟩
    simpa only [target,t,Ω,if_pos hx.1] using he
  · intro x hx
    have hxNot : x ∉ Ω := by
      have hh : x ∉ interior Ω := hx.2
      simpa only [Ω,D.carrier.isOpen.interior_eq] using hh
    have he := hEq ⟨hx.1,hCover hx⟩
    simpa only [target,if_neg hxNot] using he

end WeightedCalderon.CriticalRegularity
