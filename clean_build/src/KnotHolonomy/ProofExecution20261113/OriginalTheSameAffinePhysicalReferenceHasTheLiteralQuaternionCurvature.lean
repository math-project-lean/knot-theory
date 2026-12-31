import KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
import KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead bracket curvatureRow)
open OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet
open private readLinear read_apply from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet
open private curvature_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAffinePhysicalReferenceHasTheLiteralQuaternionCurvature

private abbrev axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private def columns (L : E4 ≃L[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k j => (L (axis j)).ofLp k

private def row (b : E4) (L : E4 ≃L[ℝ] E4) (r : Fin 4 → E4 → V)
    (j : Fin 4) (z : E4) : V :=
  ∑ k : Fin 4, columns L k j • r k (b + L z)

private def first (r : Fin 4 → E4 → V) (y : E4) (i j : Fin 4) : V :=
  fderiv ℝ (r j) y (axis i)

private def raw (r : Fin 4 → E4 → V) (y : E4) : Fin 4 → Fin 4 → V :=
  curvatureRow (fun j => r j y) (first r y)

-- The derivative acts on the first index. The coefficient that multiplies
-- the one-form itself acts on the second index.
private theorem column_expansion (L : E4 ≃L[ℝ] E4) (i : Fin 4) :
    (∑ a : Fin 4, columns L a i • axis a) = L (axis i) := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L (axis i))
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h

private theorem column_derivative (L : E4 ≃L[ℝ] E4) (D : E4 →L[ℝ] V)
    (i : Fin 4) :
    D (L (axis i)) = ∑ a : Fin 4, columns L a i • D (axis a) := by
  calc
    D (L (axis i)) = D (∑ a : Fin 4, columns L a i • axis a) :=
      congrArg D (column_expansion L i).symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

private theorem smooth_row (W U : Set E4) (b : E4) (L : E4 ≃L[ℝ] E4)
    (r : Fin 4 → E4 → V) (hm : MapsTo (fun z => b + L z) U W)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) W) (j : Fin 4) :
    ContDiffOn ℝ ∞ (row b L r j) U := by
  have ha : ContDiff ℝ ∞ (fun z => b + L z) := contDiff_const.add L.contDiff
  unfold row
  refine ContDiffOn.sum fun k _ => ?_
  exact ((hr k).comp ha.contDiffOn hm).const_smul (columns L k j)

private theorem derivative_row (b : E4) (L : E4 ≃L[ℝ] E4)
    (r : Fin 4 → E4 → V) (z : E4)
    (hr : ∀ k, DifferentiableAt ℝ (r k) (b + L z)) (j : Fin 4) :
    HasFDerivAt (row b L r j)
      (∑ k : Fin 4, columns L k j •
        (fderiv ℝ (r k) (b + L z)).comp L.toContinuousLinearMap) z := by
  have ha : HasFDerivAt (fun x => b + L x) L.toContinuousLinearMap z :=
    L.toContinuousLinearMap.hasFDerivAt.const_add b
  unfold row
  refine HasFDerivAt.fun_sum fun k _ => ?_
  have hk := (hr k).hasFDerivAt.comp z ha
  exact hk.const_smul (columns L k j)

private theorem derivative_entries (b : E4) (L : E4 ≃L[ℝ] E4)
    (r : Fin 4 → E4 → V) (z : E4)
    (hr : ∀ k, DifferentiableAt ℝ (r k) (b + L z)) :
    first (row b L r) z = fun i j =>
      ∑ a : Fin 4, ∑ c : Fin 4,
        (columns L a i * columns L c j) • first r (b + L z) a c := by
  funext i j
  calc
    first (row b L r) z i j =
        ∑ c : Fin 4, columns L c j • fderiv ℝ (r c) (b + L z) (L (axis i)) := by
      unfold first
      rw [(derivative_row b L r z hr j).fderiv]
      simp only [sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    _ = ∑ c : Fin 4, ∑ a : Fin 4,
        (columns L a i * columns L c j) • first r (b + L z) a c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [column_derivative, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, mul_comm]
      rfl
    _ = _ := Finset.sum_comm

private theorem curvature_row (b : E4) (L : E4 ≃L[ℝ] E4)
    (r : Fin 4 → E4 → V) (z : E4)
    (hr : ∀ k, DifferentiableAt ℝ (r k) (b + L z)) (i j : Fin 4) :
    raw (row b L r) z i j =
      ∑ a : Fin 4, ∑ c : Fin 4,
        (columns L a i * columns L c j) • raw r (b + L z) a c := by
  unfold raw
  rw [derivative_entries b L r z hr]
  exact curvature_pullback (columns L) (fun a => r a (b + L z))
    (first r (b + L z)) i j

-- Transporting the derivative through the real-linear read is independent
-- of the bracket identity.
private theorem derivative_read (T : V →L[ℝ] Quaternion ℝ)
    (s : Fin 4 → E4 → V) (z : E4)
    (hs : ∀ k, DifferentiableAt ℝ (s k) z) (i j : Fin 4) :
    fderiv ℝ (fun x => T (s j x)) z (axis i) = T (first s z i j) := by
  have h : HasFDerivAt (fun x => T (s j x))
      (T.comp (fderiv ℝ (s j) z)) z :=
    T.hasFDerivAt.comp z (hs j).hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem curvature_read (T : V →L[ℝ] Quaternion ℝ)
    (hT : ∀ v w, T (bracket v w) = T v * T w - T w * T v)
    (s : Fin 4 → E4 → V) (z : E4)
    (hs : ∀ k, DifferentiableAt ℝ (s k) z) (i j : Fin 4) :
    fderiv ℝ (fun x => T (s j x)) z (axis i) -
        fderiv ℝ (fun x => T (s i x)) z (axis j) +
        T (s i z) * T (s j z) - T (s j z) * T (s i z) =
      T (raw s z i j) := by
  rw [derivative_read T s z hs i j, derivative_read T s z hs j i]
  unfold raw curvatureRow
  rw [map_add, map_sub, hT, add_sub_assoc]

private theorem continuous_raw (W : Set E4) (hW : IsOpen W)
    (r : Fin 4 → E4 → V) (hr : ∀ k, ContDiffOn ℝ ∞ (r k) W) (i j : Fin 4) :
    ContinuousOn (fun y => raw r y i j) W := by
  have hd (a c : Fin 4) : ContinuousOn (fun y => first r y a c) W :=
    ((hr c).continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have hb : ContinuousOn (fun y => bracket (r i y) (r j y)) W :=
    (bracket.continuous.comp_continuousOn (hr i).continuousOn).clm_apply
      (hr j).continuousOn
  exact ((hd i j).sub (hd j i)).add hb

-- Work on the open image in the original coordinates. No statement on
-- the boundary or on the measure of its affine preimage is needed.
private theorem flat_on_image (W U : Set E4) (hW : IsOpen W) (hU : IsOpen U)
    (b : E4) (L : E4 ≃L[ℝ] E4) (r : Fin 4 → E4 → V)
    (hm : MapsTo (fun z => b + L z) U W)
    (hr : ∀ k, ContDiffOn ℝ ∞ (r k) W)
    (hae : ∀ᵐ y ∂volume.restrict ((fun z => b + L z) '' U),
      ∀ i j, raw r y i j = 0) :
    ∀ z ∈ U, ∀ i j, raw r (b + L z) i j = 0 := by
  let H := L.toHomeomorph.trans (Homeomorph.addLeft b)
  let D := H '' U
  have ho : IsOpen D := H.isOpenMap U hU
  have hsub : D ⊆ W := hm.image_subset
  have hreg : D ⊆ closure (interior D) := by
    rw [ho.interior_eq]
    exact subset_closure
  intro z hz i j
  have he : (fun y => raw r y i j) =ᵐ[volume.restrict D] (fun _ => (0 : V)) :=
    hae.mono fun _ hy => hy i j
  have hc := (continuous_raw W hW r hr i j).mono hsub
  have heq := Measure.eqOn_of_ae_eq he hc continuousOn_const hreg
  exact heq (show H z ∈ D from mem_image_of_mem H hz)

theorem the_same_affine_physical_reference_has_the_literal_quaternion_curvature :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  ∀ W U : Set E4, IsOpen W → IsOpen U →
  ∀ (b : E4) (L : E4 ≃L[ℝ] E4) (r : Fin 4 → E4 → V),
    let α := fun z => b + L z
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let P := fun i j => (L (e j)).ofLp i
    let Rc := fun i z => ∑ k : Fin 4, P k i • r k (α z)
    let B := fun i z => ψ (matrixRead (Rc i z))
    let K := fun z => curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i))
    let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (e i)
    MapsTo α U W → (∀ j, ContDiffOn ℝ ∞ (r j) W) →
    (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
      ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
    (∀ z ∈ U, ∀ i j,
      d i (B j) z - d j (B i) z + B i z * B j z - B j z * B i z =
        ψ (matrixRead (∑ a : Fin 4, ∑ c : Fin 4, (P a i * P c j) • K (α z) a c))) ∧
    ((∀ᵐ y ∂volume.restrict (α '' U), ∀ i j, K y i j = 0) →
      ∀ z ∈ U, ∀ i j,
        d i (B j) z - d j (B i) z + B i z * B j z - B j z * B i z = 0) := by
  intro ρ ψ hρ hψ W U hW hU b L r α e P Rc B K d hm hr
  obtain ⟨hinv, halg, _⟩ :=
    the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set
      ρ ψ hρ hψ
  let T := readLinear ψ
  have hT (v w : V) : T (bracket v w) = T v * T w - T w * T v :=
    (halg v w).2.2.1
  have hRc (j : Fin 4) : ContDiffOn ℝ ∞ (Rc j) U :=
    smooth_row W U b L r hm hr j
  have hB (j : Fin 4) : ContDiffOn ℝ ∞ (B j) U :=
    T.contDiff.comp_contDiffOn (hRc j)
  have hread (j : Fin 4) (z : E4) :
      (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z) := by
    have h := hinv (Rc j z)
    exact ⟨h.2, h.1⟩
  have hcurv (z : E4) (hz : z ∈ U) (i j : Fin 4) :
      d i (B j) z - d j (B i) z + B i z * B j z - B j z * B i z =
        ψ (matrixRead (∑ a : Fin 4, ∑ c : Fin 4, (P a i * P c j) • K (α z) a c)) := by
    have hlocal (k : Fin 4) : DifferentiableAt ℝ (Rc k) z :=
      ((hRc k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have horig (k : Fin 4) : DifferentiableAt ℝ (r k) (α z) :=
      ((hr k).contDiffAt (hW.mem_nhds (hm hz))).differentiableAt (by simp)
    calc
      _ = T (raw Rc z i j) := curvature_read T hT Rc z hlocal i j
      _ = T (∑ a : Fin 4, ∑ c : Fin 4, (P a i * P c j) • K (α z) a c) :=
        congrArg T (curvature_row b L r z horig i j)
      _ = _ := read_apply ψ _
  refine ⟨fun j => ⟨hRc j, hB j, hread j⟩, hcurv, ?_⟩
  intro hae z hz i j
  have hzero : ∀ a c, K (α z) a c = 0 :=
    flat_on_image W U hW hU b L r hm hr hae z hz
  rw [hcurv z hz i j]
  change T (∑ a : Fin 4, ∑ c : Fin 4, (P a i * P c j) • K (α z) a c) = 0
  simp only [hzero, smul_zero, Finset.sum_const_zero, map_zero]

private theorem checkedExpected :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  ∀ W U : Set E4, IsOpen W → IsOpen U →
  ∀ (b : E4) (L : E4 ≃L[ℝ] E4) (r : Fin 4 → E4 → V),
    let α := fun z => b + L z
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let P := fun i j => (L (e j)).ofLp i
    let Rc := fun i z => ∑ k : Fin 4, P k i • r k (α z)
    let B := fun i z => ψ (matrixRead (Rc i z))
    let K := fun z => curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i))
    let d := fun (i : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (e i)
    MapsTo α U W → (∀ j, ContDiffOn ℝ ∞ (r j) W) →
    (∀ j, ContDiffOn ℝ ∞ (Rc j) U ∧ ContDiffOn ℝ ∞ (B j) U ∧
      ∀ z, (B j z).re = 0 ∧ ρ (B j z) = matrixRead (Rc j z)) ∧
    (∀ z ∈ U, ∀ i j,
      d i (B j) z - d j (B i) z + B i z * B j z - B j z * B i z =
        ψ (matrixRead (∑ a : Fin 4, ∑ c : Fin 4, (P a i * P c j) • K (α z) a c))) ∧
    ((∀ᵐ y ∂volume.restrict (α '' U), ∀ i j, K y i j = 0) →
      ∀ z ∈ U, ∀ i j,
        d i (B j) z - d j (B i) z + B i z * B j z - B j z * B i z = 0) := the_same_affine_physical_reference_has_the_literal_quaternion_curvature

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAffinePhysicalReferenceHasTheLiteralQuaternionCurvature
