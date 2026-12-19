module
public import FullPaperC1AlphaCoefficientSourceBridge
public import FullPaperBoundaryGermRealSourceBridge
public import C1AlphaCompactFiniteBoundaryDNGermUniqueness
/-! Complete Corollary 6.3 in the Mathlib-only PalomarPaper vocabulary.
The full big C1,alpha coefficient compactness and full big C2,alpha boundary
germs are connected by proved norm/topology/trace homeomorphisms, not inputs.
The same fixed data/common margin and every original weak solution are kept.
Codex AI; the separately reviewed source Corollary and its analytic proofs
are reused without changing assumptions or conclusions. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon WeightedCalderon.CriticalRegularity
open scoped ContDiff NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (hn : 3 ≤ m+1)
    (p : ℝ) (hp : 1<p) (hp2 : p≠2) [Fact (1≤ENNReal.ofReal p)]
    (a : ℝ≥0) (ha : 0<a) (ha1 : a<1)
    (K : Set (SmoothC1AlphaWeight D a)) (hK : IsCompact K) (hKne : K.Nonempty) :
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
  let e := smoothC1AlphaWeightSourceHomeomorph D a
  let KS := e '' K
  have hKS : IsCompact KS :=
    (smoothC1AlphaWeightSourceHomeomorph_isCompact_iff D a K).mpr hK
  have hKSne : KS.Nonempty := hKne.image e
  let into : K → KS := fun x => ⟨e x.val,⟨x.val,x.property,rfl⟩⟩
  obtain ⟨N,f,c,US,hN,hc,hStates,hMargin,hUnique⟩ :=
    exists_actual_finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness
      (toSourceDomain D) hn p hp hp2 a ha ha1 KS hKS hKSne
  let U : K → Fin N → Space (m+1) → ℝ := fun x => US (into x)
  refine ⟨N,f,c,U,hN,hc,?_,?_,?_,?_⟩
  · intro i
    exact (smoothBoundaryFunction_iff_compact_ambient D _).mpr
      ⟨(f i).toFun,(f i).contDiff,(f i).hasCompactSupport,fun _ => rfl⟩
  · intro x i
    have hs := hStates (into x) i
    have hr : smoothClosedC1AlphaWeightRepresentative (into x).val=
        smoothC1AlphaWeightRepresentative x.val := rfl
    refine ⟨hs.1,(weakSolution_iff_source D.carrier p
      (smoothC1AlphaWeightRepresentative x.val) (U x i) (gradient (U x i))).mpr ?_,
      hs.2.2.1,hs.2.2.2.1,?_⟩
    · simpa only [hr,U,toSourceDomain] using hs.2.1
    · intro u g hu ht
      apply hs.2.2.2.2 u g
      · simpa only [hr,U,toSourceDomain] using
          (weakSolution_iff_source D.carrier p
            (smoothC1AlphaWeightRepresentative x.val) u g).mp hu
      · exact ht
  · intro x
    exact hMargin (into x)
  · intro x1 x2 hGerm
    apply e.injective
    apply hUnique (into x1) (into x2)
    intro i
    have hγ1 : SmoothPositiveWeight D.carrier
        (smoothC1AlphaWeightRepresentative x1.val) :=
      (Classical.choose_spec x1.val.property).1
    have hγ2 : SmoothPositiveWeight D.carrier
        (smoothC1AlphaWeightRepresentative x2.val) :=
      (Classical.choose_spec x2.val.property).1
    have h := (sameFullC2DNGermAt_smooth_iff_source D (by omega) hp a ha ha1
      (smoothC1AlphaWeightRepresentative x1.val)
      (smoothC1AlphaWeightRepresentative x2.val) hγ1 hγ2
      (f i).toFun (f i).contDiff).mp (hGerm i)
    exact h

end PalomarPaper
