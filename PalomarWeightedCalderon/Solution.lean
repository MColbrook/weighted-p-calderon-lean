module
public import PalomarWeightedCalderon.AllPaperClaims
public import FullPaperClosedFiniteNonlinearCorrections
public import FullPaperLiteralConjugatedCorrectionBallBounds
public import FullPaperBoundarySymbolInRegularCollar
public import FullPaperNormalJetGreenComparison
public import FullPaperCellSourceBridge
public import FullPaperFluxQuadraticGlobalUniqueness
public import FullPaperLocalGreenSingularitySource
public import FullPaperLocalGreenSourceTheorems
public import FullPaperLocalPhysicalGaugeSource
public import FullPaperNoncriticalBoundaryReduction
public import FullPaperNoncriticalExistence
public import FullPaperOriginalDNGlobalUniqueness
public import FullPaperQuadraticComposition
public import FullPaperRegularCollarLiftExistence
public import FullPaperSecondVariation
public import FullPaperWeightedGreenSource
public import production_contract_assembly.Corollary63PublicAdapter
public import production_contract_assembly.OriginalWeightAdapters
/-! Proofs of the 26 statements in the separate, Mathlib-only Challenge.
See the reading guide in the README for the correspondence with the paper. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter MeasureTheory TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] WeightedCalderon.NumeralContext.neZero2

theorem palomar_nonlinear_DN_global_uniqueness :
∀ {m : ℕ}
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 < m + 1)
    (p : ℝ) (hp : 1 < p) (hpne : p ≠ 2)
    (γ1 γ2 : Space (m + 1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (hDN : SameNonlinearDN D.carrier p γ1 γ2),
EqOn γ1 γ2 (closure (D.carrier : Set (Space (m + 1)))) := PalomarPaper.nonlinear_DN_global_uniqueness

theorem palomar_noncritical_solution :
∀ (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (O : Set (Space n)) (hO : IsOpen O) (K : Set (Space n))
    (hK : IsCompact K) (hKO : K ⊆ O) (γ : Space n → ℝ)
    (hγ : ContDiffOn ℝ ∞ γ O) (hγpos : ∀ x ∈ O, 0 < γ x),
∃ (W : TopologicalSpace.Opens (Space n)) (u : Space n → ℝ),
      K ⊆ (W : Set (Space n)) ∧ IsCompact (closure (W : Set (Space n))) ∧
      closure (W : Set (Space n)) ⊆ O ∧ ContDiffOn ℝ ∞ u (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖_root_.gradient u x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, coordinatePartial i
        (fun y => γ y * ‖_root_.gradient u y‖ ^ (p - 2) * _root_.gradient u y i) x) = 0) ∧
      ∀ φ : SmoothTest W,
        (∫ x : Space n, ⟪((γ x * ‖_root_.gradient u x‖ ^ (p - 2)) • _root_.gradient u x),
          _root_.gradient (φ : Space n → ℝ) x⟫_ℝ) = 0 := PalomarPaper.noncritical_solution

theorem palomar_smooth_noncritical_Dirichlet_datum :
∀ {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ),
∃ (f u : Space n → ℝ) (W : TopologicalSpace.Opens (Space n)),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      MemW1p D.carrier p f (_root_.gradient f) ∧
      IsWeakSolution D.carrier p γ u (_root_.gradient u) ∧
      SameTrace D.carrier p u f (_root_.gradient u) (_root_.gradient f) ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), f x = u x) ∧
      closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)) ∧
      ContDiffOn ℝ ∞ u (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖_root_.gradient u x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, coordinatePartial i
        (fun y => γ y * ‖_root_.gradient u y‖ ^ (p - 2) * _root_.gradient u y i) x) = 0) ∧
      ∀ (v : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ v g → SameTrace D.carrier p v f g (_root_.gradient f) →
        u =ᵐ[domainMeasure D.carrier] v ∧ _root_.gradient u =ᵐ[domainMeasure D.carrier] g := PalomarPaper.smooth_noncritical_Dirichlet_datum

theorem palomar_second_variation :
SecondVariation ∧ NoncriticalBoundaryReduction ∧
(∀ {m : ℕ} (D : SmoothBoundedDomain (m+1))
  (O : Set (Space (m+1))) (hO : IsOpen O)
  (eta K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1)))),
  tsupport eta.toFun∩frontier (D.carrier : Set (Space (m+1)))⊆O →
  ∃ phi : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
    tsupport phi.toFun⊆O ∧
    EqOn phi.toFun (fun x => eta x*K x)
      (frontier (D.carrier : Set (Space (m+1))))) := by
  refine ⟨PalomarPaper.second_variation,PalomarPaper.noncritical_boundary_reduction,?_⟩
  intro m D O hO eta K hEta
  exact PalomarPaper.exists_compact_regular_collar_boundary_lift D O hO eta K hEta

theorem palomar_boundary_symbol_in_regular_collar :
BoundarySymbolInRegularCollar := PalomarPaper.boundary_symbol_in_regular_collar

theorem palomar_cell_periodic_kernel :
∀ (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v),
((∀ s, cellOperator p v s = 0) ↔
      ∃ α β : ℝ, ∀ s, v s = α * wolffWave p s + β * wolffSlope p s) ∧
    ((∀ s, cellOperator p v s = 0) →
      Function.Periodic v (profilePeriod p)) := PalomarPaper.cell_periodic_kernel

theorem palomar_cell_periodic_range :
∀ (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFp : Function.Periodic F (profilePeriod p)),
(∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
      Function.Periodic v (profilePeriod p) ∧
      ∀ s, cellOperator p v s = F s) ↔
      cellMomentAmplitude p F = 0 ∧ cellMomentPhase p F = 0 := PalomarPaper.cell_periodic_range

theorem palomar_cell_transport_complex_equivalence :
∀ {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (F : Space (n+2) × ℝ → ℝ) (ell theta : Space (n+2) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U),
(∃ v : Space (n+2) × ℝ → ℝ,
      IsCellTransportFamily p U 0 1 F ell theta v) ↔
      ∀ x ∈ U,
        coordinateDbar 0 1 (complexSlowField ell theta) x =
        -((cellMomentAmplitude p (fun s => F (x,s)) : ℂ) +
          Complex.I * (cellMomentPhase p (fun s => F (x,s)) : ℂ)) /
            (Real.pi * p : ℂ) := PalomarPaper.cell_transport_complex_equivalence

theorem palomar_cell_transport_normalized_unique :
∀ {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (F : Space (n+2) × ℝ → ℝ) (ell theta : Space (n+2) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U),
((∃ v : Space (n+2) × ℝ → ℝ,
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) v) ↔
      ∀ x ∈ U,
        coordinateDbar 0 1 (complexSlowField ell theta) x =
        -((cellMomentAmplitude p (fun s => F (x,s)) : ℂ) +
          Complex.I * (cellMomentPhase p (fun s => F (x,s)) : ℂ)) /
            (Real.pi * p : ℂ)) ∧
      ∀ (v w : Space (n+2) × ℝ → ℝ),
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) v →
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) w →
        EqOn v w (U ×ˢ (univ : Set ℝ)) := PalomarPaper.cell_transport_normalized_unique

theorem palomar_cell_transport_local_triple :
∀ {n : ℕ} (p : ℝ) (hp : 1 < p)
    (K U : Set (Space (n+2))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (F : Space (n+2) × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p)),
∃ (ell theta : Space (n+2) → ℝ) (v : Space (n+2) × ℝ → ℝ)
      (V : Set (Space (n+2))),
      ContDiff ℝ ∞ ell ∧ ContDiff ℝ ∞ theta ∧
      HasCompactSupport ell ∧ HasCompactSupport theta ∧
      ContDiff ℝ ∞ v ∧ HasCompactSlowSupport v ∧
      (∀ x, Function.Periodic (fun s => v (x,s)) (profilePeriod p)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsNormalizedCellFamily p V
        (fun z => -transportFamily p 0 1 F ell theta z) v := PalomarPaper.cell_transport_local_triple

theorem palomar_finite_approximation :
∀ {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (gamma : Space (n+2) → ℝ) (hgamma : ContDiffOn ℝ ∞ gamma U)
    (hpos : ∀ x∈U,0<gamma x)
    (K : Set (Space (n+2))) (hK : IsCompact K) (hKU : K⊆U) (M : ℕ),
 let logWeight := fun x => Real.log (gamma x)
 EqOn (fun x => Real.exp (logWeight x)) gamma U ∧
 (∃ (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (ε : ℝ),
      0 < ε ∧ 0 < profileCutoffRadius p ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p <
          ‖physicalNormalizedGradient h 0 1 (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε →
        (∀ k ≤ r, ∀ is : Fin k → Fin (n+2), ∀ x ∈ K,
          |h ^ k * coordinateWord (List.ofFn is)
            (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
              (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x|
                ≤ C * h ^ (M+1)) ∧
        scaledCoordinateLInftyCNorm h r K
          (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h))
              ≤ ENNReal.ofReal (C * h ^ (M+1))) := PalomarPaper.finite_approximation_positive_weight

theorem palomar_conjugated_right_inverse :
∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Space (n+2))} {V : Set (Space (n+2))}
    (p : ℝ) (hp : 1<p) (d : SmoothProfileCoefficients (n+2) (profilePeriod p))
    (M : ℕ) (gamma : Space (n+2) → ℝ)
    (B : Set (Space (n+2))) (hB : IsOpen B) (hgamma : ContDiffOn ℝ ∞ gamma B) (hpos : ∀ x∈B,0<gamma x)
    (hAvg : MapsTo (averagedInverseCoordinates p)
      (closure (Ω : Set (Space (n+2)))) B)
    (hΩ : Bornology.IsBounded (Ω : Set (Space (n+2))))
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V⊆Ω),
 let c := fun x => Real.log (gamma x)
 EqOn (fun x => Real.exp (c x)) gamma B ∧
 (∃ (q : ℝ → SecondOrderCoefficients (n+2)) (Kc h0 C0 : ℝ)
      (R : ℝ → LocalL2 Ω →L[ℝ] LocalL2 Ω),
      1≤Kc ∧ 0<h0 ∧ h0≤1 ∧ 0<C0 ∧
      (∀ h : ℝ,0<h → h≤h0 →
        MapsTo (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M)) (closure (Ω : Set (Space (n+2)))) B ∧
        IsCompact (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M) '' closure (Ω : Set (Space (n+2)))) ∧
        ‖R h‖≤C0/(h*Real.sqrt Kc) ∧
        (∀ f : LocalL2 Ω,‖R h f‖≤C0/(h*Real.sqrt Kc)*‖f‖) ∧
        (∀ φ : SmoothTest Ω,∀ y∈Ω,
          transformedLinearizedOperator p d M c h (φ : Space (n+2) → ℝ) y=
            secondOrderApply h (q h) (φ : Space (n+2) → ℝ) y) ∧
        ∀ (f : LocalL2 Ω) (φ : SmoothTest Ω),
          (∫ y in (Ω : Set (Space (n+2))),
            (R h f : Space (n+2) → ℝ) y*
              conjugatedSecondOrderAdjoint Kc h (q h) (φ : Space (n+2) → ℝ) y)=
            ∫ y in (Ω : Set (Space (n+2))),(f : Space (n+2) → ℝ) y*φ y) ∧
      ∀ k : ℕ,∃ Cs : ℝ,0<Cs ∧ ∀ h : ℝ,0<h → h≤h0 →
        ∀ F : Hk (n+2) k (Ω : Set (Space (n+2))),
          ∃ U : Hk (n+2) (k+2) V,
            hkBase U=ᵐ[volume.restrict V]
              (R h (hkCoordinate F (jetBaseIndex (n+2) k)) : Space (n+2) → ℝ) ∧
            hkScaledNorm h U≤Cs/h*hkScaledNorm h F) := PalomarPaper.conjugated_right_inverse_positive_weight

theorem palomar_quadratic_composition :
∀ (n m : ℕ) (hn : 2 ≤ n) (hm : (n : ℝ) < 2*(m : ℝ))
    (δ A : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1),
∃ B : ℝ, 0 ≤ B ∧
    ∀ (C : Fin n → Fin n → (Space n) × (Space n) → Space n)
      (hC : ∀ i j, ContDiffOn ℝ ∞ (C i j)
        {q | q.2 ∈ Metric.ball 0 (2*δ)}),
      (∀ i j, ∀ α β : JetIndex n (2*m+2),
        (jetIndexWord α).length+(jetIndexWord β).length ≤ 2*m+2 →
        ∀ q : (Space n) × (Space n), q.2 ∈ Metric.ball 0 (2*δ) →
          ‖mixedVectorWord ((jetIndexWord α).map Sum.inl ++ (jetIndexWord β).map Sum.inr)
            (C i j) q‖ ≤ A) →
      ∀ U V : VectorHk n n m univ,
        essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V) ≤ δ →
      ∃ W : VectorHk n n m univ,
        vectorHkBase W =ᵐ[volume]
          (fun x => quadraticReaction C x (vectorHkBase U x) -
            quadraticReaction C x (vectorHkBase V x)) ∧
        vectorHkNorm W ≤ B *
          ((essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V)) * vectorHkDistance U V +
            (vectorHkNorm U+vectorHkNorm V) * essentialSupNorm (fun x => vectorHkBase U x-vectorHkBase V x)) := PalomarPaper.quadratic_composition

theorem palomar_weighted_green_source :
WeightedGreenSource := PalomarPaper.weighted_green_source

theorem palomar_local_metric_continuation :
LocalMetricContinuation := PalomarPaper.local_metric_continuation

theorem palomar_local_green_singularity_and_dilation :
LocalGreenSingularityAndDilation := PalomarPaper.local_green_singularity_and_dilation

theorem palomar_local_green_second_jets :
LocalGreenSecondJets := PalomarPaper.local_green_second_jets

theorem palomar_paired_green_hessians :
PairedGreenHessians := PalomarPaper.paired_green_hessians

theorem palomar_paired_green_coordinates :
PairedGreenCoordinates := PalomarPaper.paired_green_coordinates

theorem palomar_flux_quadratic_global_uniqueness :
∀ {m : ℕ}
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 < m + 1)
    (p : ℝ) (hp : 1 < p) (hpne : p ≠ 2)
    (γ1 γ2 : Space (m + 1) → ℝ)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (f0 : Space (m + 1) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u1 : Space (m + 1) → ℝ) (g1 : Space (m + 1) → Space (m + 1))
    (hu1 : IsWeakSolution D.carrier p γ1 u1 g1)
    (ht1 : SameTrace D.carrier p u1 f0 g1 (gradient f0))
    (hg1 : ContinuousOn g1 (closure (D.carrier : Set (Space (m + 1)))))
    (hNon1 : ∀ x ∈ closure (D.carrier : Set (Space (m + 1))), g1 x ≠ 0)
    (hFlux : SameFluxAtOneDatum D.carrier p γ1 γ2 f0 (gradient f0))
    (hQ : ∀ φ : SmoothTest (⊤ : Opens (Space (m + 1))),
      quadraticBoundaryValue D.carrier p γ1 f0 (gradient f0)
          φ.toFun (gradient φ.toFun) =
        quadraticBoundaryValue D.carrier p γ2 f0 (gradient f0)
          φ.toFun (gradient φ.toFun)),
EqOn γ1 γ2 (closure (D.carrier : Set (Space (m + 1)))) := PalomarPaper.flux_quadratic_global_uniqueness

theorem palomar_boundary_gauge_identity :
BoundaryGaugeIdentity := PalomarPaper.boundary_gauge_identity

theorem palomar_overlap_gauge_identity :
OverlapGaugeIdentity := PalomarPaper.overlap_gauge_identity

theorem palomar_finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness :
∀ {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1)
    (p : ℝ) (hp : 1<p) (hp2 : p≠2)
    (a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (K : Set (SmoothC1AlphaWeight D a)) (hK : IsCompact K) (hKne : K.Nonempty),
∃ (N : ℕ)
      (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))))
      (c : ℝ) (U : K → Fin N → Space (m+1) → ℝ),
      1≤N ∧ 0<c ∧
      (∀ i,SmoothBoundaryFunction D
        (fun P : frontier (D.carrier : Set (Space (m+1))) => (f i).toFun P)) ∧
      (∀ x i,ContDiff ℝ 1 (U x i) ∧
        IsWeakSolution D.carrier p (smoothC1AlphaWeightRepresentative x.val)
          (U x i) (gradient (U x i)) ∧
        SameTrace D.carrier p (U x i) (f i).toFun
          (gradient (U x i)) (gradient (f i).toFun) ∧
        EqOn (U x i) (f i).toFun (frontier (D.carrier : Set (Space (m+1)))) ∧
        ∀ (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1)),
          IsWeakSolution D.carrier p (smoothC1AlphaWeightRepresentative x.val) u g →
          SameTrace D.carrier p u (f i).toFun g (gradient (f i).toFun) →
          U x i=ᵐ[domainMeasure D.carrier]u ∧
          gradient (U x i)=ᵐ[domainMeasure D.carrier]g) ∧
      (∀ x,∃ i : Fin N,∀ y∈closure (D.carrier : Set (Space (m+1))),
        c≤‖gradient (U x i) y‖ ∧ gradient (U x i) y≠0) ∧
      ∀ x1 x2 : K,
        (∀ i : Fin N,SameFullC2DNGermAt D p a
          (smoothC1AlphaWeightRepresentative x1.val)
          (smoothC1AlphaWeightRepresentative x2.val)
          (fun P : frontier (D.carrier : Set (Space (m+1))) => (f i).toFun P)) →
        x1.val=x2.val := by
  exact @PalomarPaper.finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness_public

theorem palomar_normal_jet_green_comparison : NormalJetGreenComparison :=
  PalomarPaper.normal_jet_green_comparison

theorem palomar_literal_conjugated_correction_ball_bounds :
  LiteralConjugatedCorrectionBallBounds := PalomarPaper.literal_conjugated_correction_ball_bounds

theorem palomar_closed_finite_nonlinear_corrections :
  ClosedFiniteNonlinearCorrections := PalomarPaper.closed_finite_nonlinear_corrections

end PalomarPaper
end
