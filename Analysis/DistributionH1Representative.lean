module

public import DistributionL2Representative
public import NativeDerivativeTest
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors

/-! A real native distribution with actual L2 bounds for its value-test and
coordinate-derivative-test actions has a CONSTRUCTED genuine H1 graph.
The derivative bounds are explicit analytic hypotheses of this functional
analysis lemma; the harmonic inverse argument must derive them separately.
No H1, weak-gradient or representative certificate is supplied.
Author: Codex AI. Reuse the proved actual distribution/Riesz bridge
(Codex AI), Mathlib line-derivative CLM/Hahn-Banach/Riesz
(Apache-2.0), and PDEAtlas genuine weak-derivative/graph constructors
(Apache-2.0). Metric-volume transport and elliptic smoothing are separate. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal Sobolev
open SobolevSpace.GraphSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_distribution_L2_coordinate_weak_derivatives
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (C₀ : ℝ≥0) (C : Fin n → ℝ≥0)
    (hT : ∀ φ : 𝓓(Ω,ℝ),
      ‖T φ‖ ≤ (C₀ : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖)
    (hD : ∀ i (φ : 𝓓(Ω,ℝ)),
      ‖T (nativeCoordinateTest i φ)‖ ≤
        (C i : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :
    ∃ (u : DerivLp n 2 (Ω : Set E)) (g : Fin n → DerivLp n 2 (Ω : Set E)),
      ‖u‖ ≤ (C₀ : ℝ) ∧ (∀ i, ‖g i‖ ≤ (C i : ℝ)) ∧
      (∀ i, SobolevSpace.HasWeakDerivativeOn (Ω : Set E) [i]
        (u : E → ℝ) (g i : E → ℝ)) ∧
      T = Distribution.ofFun Ω (u : E → ℝ)
        ((volume : Measure E).restrict (Ω : Set E)) ⊤ := by
  classical
  obtain ⟨u,hu,hrep⟩ := exists_distribution_L2_representative Ω T C₀ hT
  have hcoord (i : Fin n) :
      ∃ g : DerivLp n 2 (Ω : Set E), ‖g‖ ≤ (C i : ℝ) ∧
        SobolevSpace.HasWeakDerivativeOn (Ω : Set E) [i]
          (u : E → ℝ) (g : E → ℝ) := by
    let D : 𝓓'(Ω,ℝ) :=
      -(T.comp (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤)
        ℝ (EuclideanSpace.single i 1)))
    have hbound (φ : 𝓓(Ω,ℝ)) :
        ‖D φ‖ ≤ (C i : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ := by
      change ‖-T (nativeCoordinateTest i φ)‖ ≤ _
      simpa only [norm_neg] using hD i φ
    obtain ⟨g,hg,hgrep⟩ := exists_distribution_L2_representative Ω D (C i) hbound
    refine ⟨g,hg,?_⟩
    refine ⟨?_,?_,?_⟩
    · exact SobolevSpace.memLp_locallyIntegrableOn_domain (Lp.memLp u) (by norm_num)
    · exact SobolevSpace.memLp_locallyIntegrableOn_domain (Lp.memLp g) (by norm_num)
    · intro φ hφ
      let ψ : 𝓓(Ω,ℝ) :=
        ⟨(φ : E → ℝ),φ.contDiff,φ.hasCompactSupport,hφ⟩
      have hv := (hrep (nativeCoordinateTest i ψ)).2
      have hd := (hgrep ψ).2
      change -T (nativeCoordinateTest i ψ) =
        ∫ x in Ω, g x * ψ x at hd
      have hv' : T (nativeCoordinateTest i ψ) =
          ∫ x in Ω, u x * PDE.partialDeriv i (φ : E → ℝ) x := by
        have hpsi : (ψ : E → ℝ) = (φ : E → ℝ) := rfl
        simpa only [nativeCoordinateTest_apply,hpsi] using hv
      have hid : (∫ x in Ω, u x * PDE.partialDeriv i (φ : E → ℝ) x) =
          -(∫ x in Ω, g x * φ x) := by
        change -T (nativeCoordinateTest i ψ) = ∫ x in Ω, g x * φ x at hd
        linarith only [hv',hd]
      simpa only [PDE.iteratedPartialDeriv,List.length_cons,List.length_nil,
        Nat.zero_add,pow_one,neg_one_mul,TestFunction.toFun_eq_coe] using hid
  choose g hgn hweak using hcoord
  refine ⟨u,g,hu,hgn,hweak,?_⟩
  have hloc : LocallyIntegrableOn (u : E → ℝ) Ω
      ((volume : Measure E).restrict (Ω : Set E)) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  ext φ
  rw [Distribution.ofFun_apply hloc]
  simpa only [smul_eq_mul,mul_comm] using (hrep φ).2

theorem exists_distribution_native_H1_of_coordinate_test_bounds
    (Ω : Opens E) (T : 𝓓'(Ω,ℝ)) (C₀ : ℝ≥0) (C : Fin n → ℝ≥0)
    (hT : ∀ φ : 𝓓(Ω,ℝ),
      ‖T φ‖ ≤ (C₀ : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖)
    (hD : ∀ i (φ : 𝓓(Ω,ℝ)),
      ‖T (nativeCoordinateTest i φ)‖ ≤
        (C i : ℝ) * ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖) :
    ∃ W : WkpSpaceOn n 1 2 (Ω : Set E),
      ‖wkpBaseCoordinateCLM W‖ ≤ (C₀ : ℝ) ∧
      (∀ i, ‖wkpCoordinateCLM (singleDerivIndex n i) W‖ ≤ (C i : ℝ)) ∧
      T = Distribution.ofFun Ω (wkpBaseCoordinateCLM W : E → ℝ)
        ((volume : Measure E).restrict (Ω : Set E)) ⊤ := by
  classical
  obtain ⟨u,g,hu,hg,hweak,hrep⟩ :=
    exists_distribution_L2_coordinate_weak_derivatives Ω T C₀ C hT hD
  let rows : DerivIndex n 1 → E → ℝ :=
    firstOrderRows (u : E → ℝ) (fun i => (g i : E → ℝ))
  have hm (a : DerivIndex n 1) :
      MemLp (rows a) 2 (SobolevSpace.domainMeasure n (Ω : Set E)) := by
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · simpa only [rows,firstOrderRows_baseIndex] using Lp.memLp u
    · simpa only [rows,firstOrderRows_singleDerivIndex] using Lp.memLp (g i)
  have hw (a : DerivIndex n 1) :
      SobolevSpace.HasWeakDerivativeOn (Ω : Set E) a.toList
        (u : E → ℝ) (rows a) := by
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · simpa only [rows,firstOrderRows_baseIndex,baseIndex_toList] using
        SobolevSpace.hasWeakDerivativeOn_nil
          (SobolevSpace.memLp_locallyIntegrableOn_domain (Lp.memLp u) (by norm_num))
    · simpa only [rows,firstOrderRows_singleDerivIndex,singleDerivIndex_toList] using
        hweak i
  let W : WkpSpaceOn n 1 2 (Ω : Set E) :=
    mkWkpSpaceOnOfWeakDerivatives (u : E → ℝ) rows
      (firstOrderRows_baseIndex _ _) hm hw
  have hrow (a : DerivIndex n 1) :
      (wkpCoordinateCLM a W : E → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] rows a := by
    simpa only [W,wkpCoordinateCLM_apply] using
      mkWkpSpaceOnOfWeakDerivatives_apply_ae (u : E → ℝ) rows
        (firstOrderRows_baseIndex _ _) hm hw a
  have hbase : wkpBaseCoordinateCLM W = u := by
    apply Lp.ext
    simpa only [wkpBaseCoordinateCLM,rows,firstOrderRows_baseIndex] using
      hrow (baseIndex n 1)
  have hc (i : Fin n) : wkpCoordinateCLM (singleDerivIndex n i) W = g i := by
    apply Lp.ext
    simpa only [rows,firstOrderRows_singleDerivIndex] using
      hrow (singleDerivIndex n i)
  refine ⟨W,?_,?_,?_⟩
  · simpa only [hbase] using hu
  · intro i
    simpa only [hc i] using hg i
  · simpa only [hbase] using hrep

end WeightedCalderon.DistributionRegularity
