module
public import NewtonianProductFubini
public import SubleadingNewtonianConvolution
import Mathlib.Tactic

/-! Genuine signed Newtonian kernel potentials and their source identity.
Absolute integrability is constructed from the actual bounded-ball power
product; Fubini is then used on the SAME kernel and load. The operator's
test action, genuine joint measurability and displayed Newtonian domination
remain explicit and must be derived by the Green/residual application.
No L2 residual or continuity of the correction is assumed.
Reuse: Mathlib ordinary Bochner/Fubini calculus (Apache-2.0), the separately
reviewed Riesz mass/product bounds and source Newtonian product Fubini.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem newtonian_dominated_kernel_source_identity
    {n : ℕ} (hn : 1≤n) (k : ℕ) (hk : k<n)
    (R : ℝ) (hR : 0≤R)
    (q : EuclideanSpace ℝ (Fin n))
    (hq : q∈closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (f a b : EuclideanSpace ℝ (Fin n) → ℝ)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hMeas : AEStronglyMeasurable (fun p => K p*f p.2)
      ((volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).prod
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R))))
    (hBound : ∀ᵐ p ∂((volume.restrict
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).prod
      (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R))),
      ‖K p*f p.2‖≤C*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹))
    (ha : StronglyMeasurable a) (haM : ∀ x,‖a x‖≤M)
    (hSource : ∀ᵐ y ∂volume.restrict
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,K (x,y)*a x)=b y) :
    IntegrableOn (fun x => ∫ y in closedBall
        (0 : EuclideanSpace ℝ (Fin n)) R,K (x,y)*f y)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ∧
    (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,K (x,y)*f y)*a x)=
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,f y*b y := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  have hi := (newtonian_dominated_integral_integral_swap
    hn k hk R hR q hq (fun p => K p*f p.2) C hC hMeas hBound).1
  have htMeas : AEStronglyMeasurable
      (fun p => (K p*f p.2)*a p.1) (μ.prod μ) :=
    hMeas.mul ((ha.comp_measurable measurable_fst).aestronglyMeasurable)
  have htBound : ∀ᵐ p ∂μ.prod μ,
      ‖(K p*f p.2)*a p.1‖≤
        (C*M)*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹) := by
    filter_upwards [hBound] with p hp
    rw [norm_mul]
    calc
      _ ≤ (C*(((dist p.1 p.2)^k)⁻¹*((dist p.2 q)^k)⁻¹))*M :=
        mul_le_mul hp (haM p.1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨_ht,hswap⟩ := newtonian_dominated_integral_integral_swap
    hn k hk R hR q hq (fun p => (K p*f p.2)*a p.1)
      (C*M) (mul_nonneg hC hM) htMeas htBound
  refine ⟨hi.integral_prod_left,?_⟩
  calc
    _ = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          (K (x,y)*f y)*a x := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (integral_mul_const (a x) _).symm)
    _ = ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          (K (x,y)*f y)*a x := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hSource] with y hy
      calc
        _ = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
            (K (x,y)*a x)*f y := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x => by ring)
        _ = (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
            K (x,y)*a x)*f y := integral_mul_const _ _
        _ = f y*b y := by rw [hy];ring

theorem exists_subleading_dominated_kernel_potential_bound
    {m : ℕ} (R : ℝ) (hR : 0≤R) :
    ∃ C : ℝ,0≤C ∧
      ∀ (M : ℝ),0≤M →
      ∀ x∈closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,
      ∀ q∈closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,x≠q →
      ∀ f : EuclideanSpace ℝ (Fin (m+3)) → ℝ,
      AEStronglyMeasurable f (volume.restrict
        (closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R)) →
      (∀ᵐ y ∂volume.restrict
          (closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R),
        ‖f y‖≤M*(((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹)) →
      IntegrableOn f (closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R) ∧
      ‖∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,f y‖≤
        (M*C)/(dist x q)^m ∧
      (dist x q)^(m+1)*
        ‖∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,f y‖≤
          (M*C)*dist x q := by
  obtain ⟨C,hC,hProduct⟩ := exists_subleading_newtonian_product_bound
    (m := m) R hR
  refine ⟨C,hC,?_⟩
  intro M hM x hx q hq hxq f hf hbound
  obtain ⟨hi,hb⟩ := hProduct x hx q hq hxq
  have hmajor := hi.const_mul M
  have hint := hmajor.mono' hf hbound
  have hnorm :
      ‖∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,f y‖≤
      M*(∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,
        ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹) := by
    calc
      _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,‖f y‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,
          M*(((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹) :=
        integral_mono_ae hint.norm hmajor hbound
      _ = _ := integral_const_mul _ _
  have hfin :
      ‖∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,f y‖≤
        (M*C)/(dist x q)^m := by
    calc
      _ ≤ M*(∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (m+3))) R,
          ((dist y x)^(m+1))⁻¹*((dist y q)^(m+1))⁻¹) := hnorm
      _ ≤ M*(C/(dist x q)^m) := mul_le_mul_of_nonneg_left hb hM
      _ = _ := by ring
  refine ⟨hint,hfin,?_⟩
  have hd : 0<dist x q := dist_pos.mpr hxq
  calc
    _ ≤ (dist x q)^(m+1)*((M*C)/(dist x q)^m) :=
      mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = (M*C)*dist x q := by
      rw [pow_succ]
      field_simp [hd.ne']

end WeightedCalderon.DistributionRegularity
