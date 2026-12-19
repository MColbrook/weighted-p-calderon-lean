module
public import ActualFaceSourceCutoffCore
public import FirstLogSourceActualPhysicalScalarBoundaryExtension

/-! First-log uniform adaptation by Codex AI: constants before EVERY coefficient, physical-domain J0/J1 only. Attributed original proof. The original capped weighted weak PDE constructs a true PHYSICAL ambient
scalar C1/Holder extension near every genuine boundary point of a smooth chart.
ALL previously explicit normal-chart orthogonality, global total representatives,
source cutoffs, compact core and face-centre requirements are now DERIVED from
the actual local normal factory, true compact germ realizations, the appended
operational atlas and actual ball cutoffs. They are not supplied as certificates.
The patch and all bounds precede all regularizations and states.
The actual capped energy/global gradient bound and smooth starting atlas remain
explicit; whole-boundary finite assembly, uncapped and coefficient-family limits
are separate. Codex AI; attributed proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open SobolevSpace.Trace.HalfSpace SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_constructed_normal_physical_boundary_extension
    {m : ℕ} [Fact (0 < m+1)]
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A0 : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (aChart : Fin A0.N)
    (hE : ContDiff ℝ ∞ (fun x => A0.chart aChart x))
    (hEi : ContDiff ℝ ∞ (fun y => (A0.chart aChart).symm y))
    (p θpde : ℝ) (hp : 1<p) (hθpde : 0<θpde) (hθpde1 : θpde≤1)
    (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (hf0 : ContDiff ℝ ∞ f0)
    (Ncap : ℝ) (hNcap : 0≤Ncap) (E0 : ℝ) (hE0 : 0≤E0)
    {q : ENNReal} (hq2 : 2<q) (hqtop : q≠⊤)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θpde<k0) (hkk : k0<k1) (hk1 : k1<1)
    (P : EuclideanSpace ℝ (Fin (m+1)))
    (hPs : P ∈ (A0.chart aChart).source) (hPb : P ∈ frontier Ω)
    :
    ∃ (δ : ℝ) (aHolder Cphys Mphys Nphys : ℝ≥0),
      0 < δ ∧ 0 < aHolder ∧ aHolder < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ x∈Ω,|b x|≤J0) → (∀ x∈Ω,‖gradient b x‖≤J1) →
      ∀ ε L : ℝ,0<ε → ε≤1 → 1≤L →
      ∀ (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      (∀ w : Wkp0SpaceOn (m+1) 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure (m+1) Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure (m+1) Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure (m+1) Ω)≤E0 →
      (∀ᵐ x ∂domainMeasure (m+1) Ω,‖wkpGradientCLM U x‖≤Ncap) →
      ∃ (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (Gc : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))),
        ContDiffOn ℝ 1 v Ω ∧ ContinuousOn Gc Ω ∧
        v =ᵐ[domainMeasure (m+1) Ω] wkpBaseCoordinateCLM U ∧
        Gc =ᵐ[domainMeasure (m+1) Ω] wkpGradientCLM U ∧
        (∀ x ∈ Ω,HasFDerivAt v (innerSL ℝ (Gc x)) x) ∧
        ∃ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
          ContDiff ℝ 1 F ∧
          HolderOnWith Cphys aHolder (fderiv ℝ F)
            (closedBall P δ) ∧
          (∀ x ∈ closedBall P δ,
            ‖F x‖ ≤ Mphys) ∧
          (∀ x ∈ closedBall P δ,
            ‖fderiv ℝ F x‖ ≤ Nphys) ∧
          EqOn F v
            (closedBall P δ ∩ Ω) ∧
          EqOn F f0
            (closedBall P δ ∩ frontier Ω) := by
  classical
  obtain ⟨A,j,hP,hEP,hSource,hEg,hEgi,hQ0,hFace,hOrth⟩ :=
    exists_actual_appended_euclidean_normal_smooth_total_chart
      A0 aChart hE hEi P hPs hPb
  let E := A.chart j
  let Q := E P
  have hQt : Q ∈ E.target := E.map_source hP
  obtain ⟨z0,σ,χ,K,V,hQJoin,hσTarget,hσBound,hK,hKt,hV,hKV,hχK,hσCore,hσV,hQK,hχQ⟩ :=
    exists_actual_face_source_cutoffs_and_core E Q hQt hQ0
  have hP0K : joinTangentialNormal (z0,0) ∈ interior K := by
    rw [←hQJoin]
    exact hQK
  have hχP0 : χ.toFun =ᶠ[nhds (joinTangentialNormal (z0,0))] 1 := by
    rw [←hQJoin]
    exact hχQ
  have hOrthK : ∀ z : EuclideanSpace ℝ (Fin m),
      joinTangentialNormal (z,0) ∈ K →
      ∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪chartGradientMap (A.chart j) (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap (A.chart j) (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ = 0 := by
    intro z hz i hi
    exact hOrth _ (hKt hz) i hi
  have hCenter : (A.chart j).symm (joinTangentialNormal (z0,0)) = P := by
    rw [←hQJoin]
    exact E.left_inv hP
  obtain ⟨δ,aHolder,Cphys,Mphys,Nphys,hδ,ha,ha1,hStates⟩ :=
    exists_first_log_uniform_source_actual_physical_scalar_boundary_extension
      A hΩb hΩne j hEg hEgi p θpde hp hθpde hθpde1 f0 J0 J1 hJ1
      hf0 Ncap hNcap E0 hE0 hq2 hqtop hq hθk hkk hk1 σ σ χ σ hσTarget hσBound
      K V hK hKt hV hKV hχK hσCore hσCore hσV z0 hP0K hχP0 hOrthK
  refine ⟨δ,aHolder,Cphys,Mphys,Nphys,hδ,ha,ha1,?_⟩
  simpa only [hCenter] using hStates

end WeightedCalderon.CriticalRegularity
