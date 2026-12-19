module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import FiniteOrderActualHolderComposition
public import FiniteClassicalCommutatorHolder
public import ActualFiniteLinearJetHolder
public import ActualFiniteOrderCoordinateJetHolder
public import PDE.Spaces.Sobolev.Calculus.Slicing.FirstOrder

/-! Pure actual finite-order LINEAR normal recovery. The genuine positive
diagonal and literal conormal scalar determine the unknown normal gradient
using pinned smooth safeInv(c), finite scalar products/sums and actual
finite composition. All top Holder estimates are DERIVED from actual input
top jets on compact CONVEX K. No jointly smooth nonlinear flux, PDE,
Hessian, reciprocal-jet or desired gradient-field certificate is supplied.
Codex AI; attributed PDEAtlas Apache-2 safeInv,
Native actual scalar-product calculus, Mathlib arithmetic and reviewed
actual finite composition/vector assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_finite_safe_reciprocal_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : E → ℝ) (hf : ContDiff ℝ k f) (c : ℝ) (hc : 0<c)
    (C a : ℝ≥0) (ha : a≤1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k f) K)
    (hPositive : ∀ x∈K,c≤f x) :
    ∃ A : ℝ≥0,
      ContDiff ℝ k (fun x => SobolevSpace.Slices.safeInv c (f x)) ∧
      HolderOnWith A a
        (iteratedFDeriv ℝ k (fun x => SobolevSpace.Slices.safeInv c (f x))) K ∧
      EqOn (fun x => SobolevSpace.Slices.safeInv c (f x)) (fun x => (f x)⁻¹) K := by
  have hInv : ContDiff ℝ (k+1) (SobolevSpace.Slices.safeInv c) :=
    (SobolevSpace.Slices.contDiff_safeInv c hc).of_le (by simp)
  obtain ⟨A,hA⟩ := exists_actual_finite_order_comp_top_jet_holder
    k K hK hConv f (SobolevSpace.Slices.safeInv c) hf hInv C a ha hTop
  exact ⟨A,(hInv.of_le (by simp)).comp hf,hA,
    fun x hx => SobolevSpace.Slices.safeInv_eq_inv hc (hPositive x hx)⟩

theorem exists_actual_finite_linear_normal_gradient_reading
    {n : ℕ} (k : ℕ) (normal : Fin n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hConv : Convex ℝ K)
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (F θ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Z : EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j,ContDiff ℝ k (A i j)) (hF : ∀ i,ContDiff ℝ k (F i))
    (hθ : ∀ j,j≠normal → ContDiff ℝ k (θ j)) (hZ : ContDiff ℝ k Z)
    (CA CF Cθ CZ a : ℝ≥0) (ha : a≤1)
    (hATop : ∀ i j,HolderOnWith CA a (iteratedFDeriv ℝ k (A i j)) K)
    (hFTop : ∀ i,HolderOnWith CF a (iteratedFDeriv ℝ k (F i)) K)
    (hθTop : ∀ j,j≠normal → HolderOnWith Cθ a (iteratedFDeriv ℝ k (θ j)) K)
    (hZTop : HolderOnWith CZ a (iteratedFDeriv ℝ k Z) K)
    (c : ℝ) (hc : 0<c) (hDiagonal : ∀ x∈K,c≤A normal normal x)
    (hThetaRead : ∀ j,j≠normal → EqOn (θ j) (fun x => gradient w x j) K)
    (hFluxRead : EqOn Z (fun x => (∑ j,A normal j x*gradient w x j)-F normal x) K) :
    ∃ (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (C : ℝ≥0),
      ContDiff ℝ k G ∧ HolderOnWith C a (iteratedFDeriv ℝ k G) K ∧
      EqOn G (gradient w) K := by
  classical
  let T (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    if j=normal then 0 else A normal j x*θ j x
  have hTerm : ∀ j,∃ Cj : ℝ≥0,ContDiff ℝ k (T j) ∧
      HolderOnWith Cj a (iteratedFDeriv ℝ k (T j)) K := by
    intro j
    by_cases hj : j=normal
    · refine ⟨0,?_,?_⟩
      · simpa only [T,hj,ite_true] using
          (contDiff_const : ContDiff ℝ k (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
      · intro x hx y hy
        simp [T,hj]
    · obtain ⟨Cj,hCj⟩ := exists_actual_finite_scalar_product_top_jet_holder
        k K hK hConv (A normal j) (θ j) (hA normal j) (hθ j hj)
          CA Cθ a ha (hATop normal j) (hθTop j hj)
      exact ⟨Cj,by simpa only [T,hj,ite_false] using (hA normal j).mul (hθ j hj),
        by simpa only [T,hj,ite_false] using hCj⟩
  choose cost hTC hTH using hTerm
  have hSumC : ContDiff ℝ k (fun x => ∑ j,T j x) :=
    ContDiff.sum (fun j _ => hTC j)
  have hSumTop := actual_holder_iteratedFDeriv_finite_sum k K T hTC cost a hTH
  have hNegFTop := actual_holder_iteratedFDeriv_neg k K (F normal) CF a (hFTop normal)
  have hPlusTop : HolderOnWith (CZ+CF) a
      (iteratedFDeriv ℝ k (fun x => Z x+F normal x)) K := by
    simpa only [sub_neg_eq_add] using
      actual_holder_iteratedFDeriv_sub k K Z (fun x => -F normal x)
        hZ (hF normal).neg CZ CF a hZTop hNegFTop
  let N := fun x => Z x+F normal x-∑ j,T j x
  have hNC : ContDiff ℝ k N := (hZ.add (hF normal)).sub hSumC
  have hNTop := actual_holder_iteratedFDeriv_sub k K
    (fun x => Z x+F normal x) (fun x => ∑ j,T j x)
      (hZ.add (hF normal)) hSumC (CZ+CF) (∑ j,cost j) a hPlusTop hSumTop
  obtain ⟨Cinv,hInvC,hInvTop,hInvRead⟩ :=
    exists_actual_finite_safe_reciprocal_holder k K hK hConv
      (A normal normal) (hA normal normal) c hc CA a ha (hATop normal normal) hDiagonal
  let normalValue := fun x => SobolevSpace.Slices.safeInv c (A normal normal x)*N x
  have hNormalC : ContDiff ℝ k normalValue := hInvC.mul hNC
  obtain ⟨Cn,hNormalTop⟩ :=
    exists_actual_finite_scalar_product_top_jet_holder k K hK hConv
      (fun x => SobolevSpace.Slices.safeInv c (A normal normal x)) N
        hInvC hNC Cinv ((CZ+CF)+∑ j,cost j) a ha hInvTop hNTop
  have hNormalRead : EqOn normalValue (fun x => gradient w x normal) K := by
    intro x hx
    have hSum : (∑ j,A normal j x*gradient w x j)=
        A normal normal x*gradient w x normal+∑ j,T j x := by
      calc
        _=∑ j,((if j=normal then A normal normal x*gradient w x normal else 0)+T j x) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=normal
          · subst j;simp [T]
          · simp only [T,hj,ite_false,zero_add,hThetaRead j hj hx]
        _=_ := by rw [Finset.sum_add_distrib];simp
    have hNRead : N x=A normal normal x*gradient w x normal := by
      dsimp only [N]
      have hFluxAt : Z x=(∑ j,A normal j x*gradient w x j)-F normal x := hFluxRead hx
      rw [hFluxAt,hSum]
      ring
    have hNonzero : A normal normal x≠0 := ne_of_gt (lt_of_lt_of_le hc (hDiagonal x hx))
    have hInvAt : SobolevSpace.Slices.safeInv c (A normal normal x)=(A normal normal x)⁻¹ :=
      hInvRead hx
    change SobolevSpace.Slices.safeInv c (A normal normal x)*N x=gradient w x normal
    rw [hInvAt,hNRead,←mul_assoc,inv_mul_cancel₀ hNonzero,one_mul]
  let Coord (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    if j=normal then normalValue x else θ j x
  have hCoordC : ∀ j,ContDiff ℝ k (Coord j) := by
    intro j
    by_cases hj : j=normal
    · simpa only [Coord,hj,ite_true] using hNormalC
    · simpa only [Coord,hj,ite_false] using hθ j hj
  have hCoordTop : ∀ j,HolderOnWith (Cθ+Cn) a (iteratedFDeriv ℝ k (Coord j)) K := by
    intro j
    by_cases hj : j=normal
    · simpa only [Coord,hj,ite_true] using
        hNormalTop.mono_const (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0)≤Cθ))
    · simpa only [Coord,hj,ite_false] using
        (hθTop j hj).mono_const (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0)≤Cn))
  obtain ⟨hGC,hGTop⟩ := actual_finite_scalar_coordinate_Ck_holder_assembly
    k K Coord hCoordC (fun _ => Cθ+Cn) a hCoordTop
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun j => Coord j x)
  let Ctot : ℝ≥0 := Finset.univ.sum (fun _j : Fin n => Cθ+Cn)
  have hTotal : HolderOnWith Ctot a (iteratedFDeriv ℝ k G) K := by
    simpa only [Ctot,G] using hGTop
  refine ⟨G,Ctot,hGC,hTotal,?_⟩
  intro x hx
  ext j
  by_cases hj : j=normal
  · subst j
    simpa only [G,Coord,ite_true] using hNormalRead hx
  · simpa only [G,Coord,hj,ite_false] using hThetaRead j hj hx

end WeightedCalderon.CriticalRegularity
