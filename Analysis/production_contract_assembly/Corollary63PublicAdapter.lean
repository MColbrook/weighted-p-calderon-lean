module
public import FullPaperCorollary63
/- Public p>1 interface: the routine exponent Fact is constructed internally.
The exact full compact-C1alpha/fixed-background/full-C2alpha-germ conclusion is retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter MeasureTheory TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
theorem finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness_public :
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
  intro m D hn p hp hp2 a ha ha1 K hK hKne
  letI : Fact (1≤ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (le_of_lt hp))⟩
  exact PalomarPaper.finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness
    D hn p hp hp2 a ha ha1 K hK hKne
end PalomarPaper
end
