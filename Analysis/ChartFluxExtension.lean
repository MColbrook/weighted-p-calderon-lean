module

public import ChartGradientTraceCombination
public import ChartVectorDivergenceTransfer
public import PDE.Elliptic.Regularity.Boundary.Flux.LoadExtension
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Constructed L2 extensions of genuine chart Piola fluxes

Each actual determinant-weighted scalar L2 pullback is constructed by the
pinned load-extension theorem. Genuine compact smooth chart-Jacobian
multipliers and finite sums then construct the vector Piola extension.
No transformed L2 field, integrability or representative certificate is
assumed. Agreement is retained wherever the actual compact cutoff is one.
Author: Codex AI. Reuse PDEAtlas Team Apache-2.0
actual bounded pullback/zero-extension and finite-coordinate formulas;
Mathlib genuine L-infinity action on L2 and AE finite-sum identities.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Boundary
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_linearMap_coordinate {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    T v j=∑ i : Fin n,v i*(T (EuclideanSpace.single i 1)) j := by
  have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.map_eq_sum_smul_single T v)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

 theorem exists_actual_chartFlux_extension {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (q : Fin n → DerivLp n 2 Ω) :
    ∃ Q : Fin n → DerivLp n 2 (HalfSpace.upper n),
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ (A.chart a).target → θ.toFun y=1 →
        ∀ j,Q j y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun i => q i x)) y) j := by
  classical
  obtain ⟨C,hC,hload⟩ := exists_chartLoad_extension A a
  choose L hLnorm hLa using fun i => hload (q i)
  let β := fun i j => chartCoordinateCutoffTest (A.chart a) he hei θ i j
  let b := fun i j => testFunctionLpTop (Ω := HalfSpace.upper n) (β i j)
  let Q : Fin n → DerivLp n 2 (HalfSpace.upper n) := fun j => ∑ i : Fin n,b i j • L i
  refine ⟨Q,?_⟩
  have hs : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),
      ∀ j,Q j y=∑ i : Fin n,(b i j • L i) y :=
    ae_all_iff.2 (fun j => Lp.coeFn_fun_finsetSum Finset.univ (fun i => b i j • L i))
  have hb : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),∀ i j,b i j y=β i j y :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => testFunctionLpTop_apply_ae (β i j)))
  have hm : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),∀ i j,(b i j • L i) y=b i j y*L i y :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => by
      simpa only [smul_eq_mul,Pi.mul_apply] using! Lp.coeFn_lpSMul (r := (2 : ENNReal)) (b i j) (L i)))
  filter_upwards [hs,hb,hm,ae_all_iff.2 hLa] with y hs hb hm hl hy hθ j
  rw [hs j]
  calc
    (∑ i : Fin n,(b i j • L i) y)=
        ∑ i : Fin n,(fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y) (EuclideanSpace.single i 1)) j*
          (|(fderiv ℝ (fun z => (A.chart a).symm z) y).det| *q i ((A.chart a).symm y)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hm i j,hb i j,hl i hy]
      have hβ : β i j y=θ.toFun y*(fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y)
          (EuclideanSpace.single i 1)) j := rfl
      rw [hβ,hθ,one_mul]
    _ = (piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun i => q i x)) y) j := by
      simp only [piolaTransform,PiLp.smul_apply,smul_eq_mul]
      rw [actual_linearMap_coordinate
        (fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y))
        (WithLp.toLp 2 (fun i => q i ((A.chart a).symm y))) j]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end WeightedCalderon.CriticalRegularity
