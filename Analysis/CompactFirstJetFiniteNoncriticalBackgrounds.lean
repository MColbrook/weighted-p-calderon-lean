module
public import CompactCoefficientGradientEquicontinuity
public import ContinuousCoefficientBackgroundFamily

/-! Source-only finite NONCRITICAL backgrounds for a compact continuous family
of actual positive coefficient value/first-gradient readings. The original
nonlinear PDE supplies the common closure-gradient modulus, and the actual
coefficient energy/Ascoli/finite-cover chain supplies finitely many FIXED
smooth real boundary data and ONE positive floor. Every selected scalar is a
true original weak Dirichlet solution; actual value and gradient identify
EVERY other representative of the same datum. No solution-map continuity,
equicontinuity, cap, extension, noncriticality or finite cover is assumed.
The C1alpha norm-topology realization and nonlinear DN-germ inverse assertion
are separate compositions. Codex AI; attributed
noncritical datum, actual first-log PDE/uncapping and compact cover reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_finite_noncritical_backgrounds_on_compact_coefficient_first_jets
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (K : Set X) (hK : IsCompact K)
    (γ : X → Space n → ℝ)
    (hγ : ∀ x,SmoothPositiveWeight D.carrier (γ x))
    (hcoef : Continuous (fun x => smoothWeightClosureMap D (γ x) (hγ x)))
    (G : X → C(closure (D.carrier : Set (Space n)),Space n))
    (hG : Continuous G)
    (hGrep : ∀ x (y : closure (D.carrier : Set (Space n))),G x y=gradient (γ x) y) :
    ∃ (N : ℕ) (f : Fin N → SmoothTest (⊤ : TopologicalSpace.Opens (Space n)))
      (c : ℝ) (U : K → Fin N → Space n → ℝ),
      1≤N ∧ 0<c ∧
      (∀ x i,ContDiff ℝ 1 (U x i) ∧
        IsWeakSolution D.carrier p (γ x) (U x i) (gradient (U x i)) ∧
        SameTrace D.carrier p (U x i) ((f i) : Space n → ℝ)
          (gradient (U x i)) (gradient ((f i) : Space n → ℝ)) ∧
        EqOn (U x i) ((f i) : Space n → ℝ) (frontier (D.carrier : Set (Space n))) ∧
        ∀ (u : Space n → ℝ) (g : Space n → Space n),
          IsWeakSolution D.carrier p (γ x) u g →
          SameTrace D.carrier p u ((f i) : Space n → ℝ) g (gradient ((f i) : Space n → ℝ)) →
          U x i=ᵐ[domainMeasure D.carrier]u ∧
          gradient (U x i)=ᵐ[domainMeasure D.carrier]g) ∧
      ∀ x,∃ i : Fin N,∀ y∈closure (D.carrier : Set (Space n)),
        c≤‖gradient (U x i) y‖ ∧ gradient (U x i) y≠0 := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨U,hReg,hEqui⟩ :=
    exists_actual_equicontinuous_scalar_Dirichlet_family_on_compact_first_jets
      D hn p hp K hK γ hγ hcoef G hG hGrep
  have hWeak (x : K) (f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) :
      IsWeakSolution D.carrier p (γ x) (U x f) (gradient (U x f)) := by
    obtain ⟨a,A,B,M,ha,ha1,hProps⟩ := hReg f
    exact (hProps x).2.2.2.2.2.2.1
  have hTrace (x : K) (f : SmoothTest (⊤ : TopologicalSpace.Opens (Space n))) :
      SameTrace D.carrier p (U x f) (f : Space n → ℝ)
        (gradient (U x f)) (gradient (f : Space n → ℝ)) := by
    obtain ⟨a,A,B,M,ha,ha1,hProps⟩ := hReg f
    exact (hProps x).2.2.2.2.2.2.2.1
  obtain ⟨N,f,c,hN,hc,hCover⟩ :=
    exists_actual_finite_noncritical_backgrounds_of_continuous_coefficients_and_equicontinuity
      D hn p hp (univ : Set K) isCompact_univ
      (fun x : K => γ x) (fun x => hγ x)
      (hcoef.comp continuous_subtype_val) U
      (fun x f => gradient (U x f)) hWeak hTrace hEqui
  refine ⟨N,f,c,(fun x i => U x (f i)),hN,hc,?_,?_⟩
  · intro x i
    obtain ⟨a,A,B,M,ha,ha1,hProps⟩ := hReg (f i)
    rcases hProps x with ⟨hC,hComp,hH,hD,hV,h0,hw,ht,hAny⟩
    exact ⟨hC,hw,ht,h0,hAny⟩
  · intro x
    obtain ⟨i,hw,ht,hFloor⟩ := hCover x (mem_univ x)
    exact ⟨i,hFloor⟩

end WeightedCalderon.CriticalRegularity
