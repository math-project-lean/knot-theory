import KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFirstJetUsesItsActualPulledProductRows

universe u

def ExpectedWholeB2357 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    ∀ hn : (n : ℝ) ≠ 0,
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let End := UnitS3 × Completion.PositiveTime
      let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2
        (fun i : Fin 3 => z i.succ)
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let T := fun q => (β q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let s := extChartAt (𝓡 3) b
        let e := extChartAt (𝓡 4) q
        let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
        let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
        let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
        let a3 := EuclideanSpace.basisFun (Fin 3) ℝ
        let parameter : Model 4 → End := fun z =>
          ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
        ∃ F : End → P,
          F p = q ∧
          (∀ᶠ z in 𝓝 p,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk),
              F z = ASDGeometry.endPoint G side z hz) ∧
          let coord := e ∘ F ∘ parameter
          let J : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z r i =>
            fderiv ℝ coord z (a4 i) r
          let h := fun y => CovariantSobolev.chartMetric gB b y
          let Gprod := fun z => timeSpaceBlock 1 (h (spatial z))
          let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (a4 k)
          let dh := fun k i j : Fin 3 => fderiv ℝ (fun z => h z i j) (spatial x) (a3 k)
          coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ IsUnit (J x).det ∧
          (∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
            Gprod z i j =
              ∑ r : Fin 4, ∑ t : Fin 4,
                J z r i * CovariantSobolev.chartMetric g q (coord z) r t * J z t j) ∧
          dG = timeSpaceFirstDerivatives dh ∧
          (∀ i j : Fin 4, christoffelRows (Gprod x) dG 0 i j = 0) ∧
          (∀ out j : Fin 4, christoffelRows (Gprod x) dG out 0 j = 0) ∧
          (∀ out i : Fin 4, christoffelRows (Gprod x) dG out i 0 = 0) ∧
          (∀ out i j : Fin 3,
            christoffelRows (Gprod x) dG out.succ i.succ j.succ =
              CovariantSobolev.christoffel gB b (spatial x) out i j) ∧
          let Γ := fun l i j => christoffelRows (Gprod x) dG l i j
          let B := fun (y : Model 4) (i j : Fin 4) =>
            T (e.symm y) ![chartFrame q y i,chartFrame q y j]
          let pull := fun (z : Model 4) (i j : Fin 4) =>
            ∑ r : Fin 4, ∑ t : Fin 4, J z r i * J z t j * B (coord z) r t
          let C := fun k i j : Fin 4 =>
            fderiv ℝ (fun z => pull z i j) x (a4 k) -
              ∑ l : Fin 4, (Γ l k i * pull x l j + Γ l k j * pull x i l)
          let V := fun i : Fin 4 =>
            ∑ r : Fin 4, J x r i • chartFrame q (coord x) r
          (∀ k i j : Fin 4,
            C k i j = CovariantSobolev.jetAt ℝ g D T 1 q ![V k,V i,V j]) ∧
          let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
          ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
            (∀ i : Fin 4, phys i = ∑ j : Fin 4, L j i • V j) ∧
            let R := fun k i j : Fin 4 => ∑ a : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4,
              L a k * L b' i * L c j * C a b' c
            (∀ k i j : Fin 4,
              R k i j = CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j]) ∧
            let σ := ASDGeometry.endTimeSign side
            let aDt := fun i : Fin 3 => R 0 0 i.succ
            let yJet := fun j i : Fin 3 => R j.succ 0 i.succ
            let rot : Fin 3 → ℝ :=
              ![yJet 1 2 - yJet 2 1,yJet 2 0 - yJet 0 2,yJet 0 1 - yJet 1 0]
            let div := -(∑ i : Fin 3, yJet i i)
            let δ := fun i : Fin 4 => -(∑ j : Fin 4, R j j i)
            δ 0 = -div ∧
            (∀ i : Fin 3, δ i.succ = -(aDt i - σ * rot i)) ∧
            (∑ i : Fin 4, δ i ^ 2) =
              (∑ i : Fin 3, (aDt i - σ * rot i) ^ 2) + div ^ 2

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

private abbrev Args (d : ℕ) := Fin d → ℝ
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Slots (d : ℕ) := Fin d → Mat d
private abbrev axis (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

private def pairEval {d : ℕ} (B : Mat d) (u v : Args d) : ℝ :=
  ∑ r : Fin d, ∑ t : Fin d, u r * v t * B r t

private def tripleEval {d : ℕ} (B : Slots d) (u v w : Args d) : ℝ :=
  ∑ l : Fin d, ∑ r : Fin d, ∑ t : Fin d, u l * v r * w t * B l r t

private def derivRows {d : ℕ} (B : Model d → Mat d) (z : Model d) : Slots d :=
  fun k i j => fderiv ℝ (fun w => B w i j) z (axis d k)

private def coordRows {d : ℕ} (F : Model d → Model d) (z : Model d) : Mat d :=
  fun r i => fderiv ℝ F z (axis d i) r

private def coordSecond {d : ℕ} (F : Model d → Model d) (z : Model d) : Slots d :=
  fun r k i => fderiv ℝ (fun w => coordRows F w r i) z (axis d k)

private def column {d : ℕ} (J : Mat d) (i : Fin d) : Args d := fun r => J r i

private def readDerivative {d : ℕ} (r i : Fin d) : (Model d →L[ℝ] Model d) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) (𝕜 := ℝ) r).comp
    (ContinuousLinearMap.apply ℝ (Model d) (axis d i))

private theorem coordRows_differentiable {d : ℕ} {F : Model d → Model d} {x : Model d}
    (hF : ContDiffAt ℝ ∞ F x) (r i : Fin d) :
    DifferentiableAt ℝ (fun z => coordRows F z r i) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  exact (readDerivative r i).differentiable.differentiableAt.comp x hD

private theorem derivative_of_pullPair {d : ℕ}
    (F : Model d → Model d) (B : Model d → Mat d) (x : Model d)
    (hF : ContDiffAt ℝ ∞ F x)
    (hB : ∀ r t : Fin d, DifferentiableAt ℝ (fun y => B y r t) (F x))
    (k i j : Fin d) :
    let J := coordRows F x
    let H := coordSecond F x
    let b := B (F x)
    fderiv ℝ (fun z => pairEval (B (F z)) (column (coordRows F z) i) (column (coordRows F z) j))
        x (axis d k) =
      pairEval b (fun r => H r k i) (column J j) +
      pairEval b (column J i) (fun r => H r k j) +
      tripleEval (derivRows B (F x)) (column J k) (column J i) (column J j) := by
  let J := coordRows F x
  let H := coordSecond F x
  let b := B (F x)
  let dB := derivRows B (F x)
  let row := fun z r i => coordRows F z r i
  let bF := fun z r t => B (F z) r t
  let summand := fun z r t => row z r i * row z t j * bF z r t
  have hdF := hF.differentiableAt (by simp)
  have hdB (r t : Fin d) : DifferentiableAt ℝ (fun z => bF z r t) x := (hB r t).comp x hdF
  have hdJ (r i : Fin d) : DifferentiableAt ℝ (fun z => row z r i) x :=
    coordRows_differentiable hF r i
  have hdSummand (r t : Fin d) : DifferentiableAt ℝ (fun z => summand z r t) x :=
    ((hdJ r i).mul (hdJ t j)).mul (hdB r t)
  have hc (r t : Fin d) :
      fderiv ℝ (fun z => bF z r t) x (axis d k) = ∑ l : Fin d, J l k * dB l r t := by
    change fderiv ℝ ((fun y => B y r t) ∘ F) x (axis d k) = _
    rw [fderiv_comp x (hB r t) hdF]
    change fderiv ℝ (fun y => B y r t) (F x) (fderiv ℝ F x (axis d k)) = _
    have hSum : (∑ l : Fin d, J l k • axis d l) = fderiv ℝ F x (axis d k) := by
      simpa only [EuclideanSpace.basisFun_repr, J, coordRows] using
        (axis d).sum_repr (fderiv ℝ F x (axis d k))
    rw [← hSum, map_sum]
    simp only [map_smul, smul_eq_mul, dB, derivRows]
  have hp (r t : Fin d) :
      fderiv ℝ (fun z => summand z r t) x (axis d k) =
        (H r k i * J t j * b r t + J r i * H t k j * b r t) +
          ∑ l : Fin d, J l k * J r i * J t j * dB l r t := by
    unfold summand
    rw [fderiv_fun_mul (c := fun z => row z r i * row z t j) ((hdJ r i).mul (hdJ t j)) (hdB r t),
      fderiv_fun_mul (hdJ r i) (hdJ t j)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hc]
    change J r i * J t j * (∑ l : Fin d, J l k * dB l r t) +
      b r t * (J r i * H t k j + J t j * H r k i) = _
    rw [Finset.mul_sum]
    calc
      _ = (H r k i * J t j * b r t + J r i * H t k j * b r t) +
          ∑ l : Fin d, J r i * J t j * (J l k * dB l r t) := by ring
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
  have hSumShift :
      (∑ r : Fin d, ∑ t : Fin d, ∑ l : Fin d, J l k * J r i * J t j * dB l r t) =
        ∑ l : Fin d, ∑ r : Fin d, ∑ t : Fin d, J l k * J r i * J t j * dB l r t := by
    calc
      _ = ∑ r : Fin d, ∑ l : Fin d, ∑ t : Fin d, J l k * J r i * J t j * dB l r t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  change fderiv ℝ (fun z => ∑ r : Fin d, ∑ t : Fin d, summand z r t) x (axis d k) = _
  rw [fderiv_fun_sum (fun r _ => DifferentiableAt.fun_sum (fun t _ => hdSummand r t))]
  simp only [_root_.sum_apply]
  calc
    _ = ∑ r : Fin d, ∑ t : Fin d, fderiv ℝ (fun z => summand z r t) x (axis d k) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [fderiv_fun_sum (fun t _ => hdSummand r t), _root_.sum_apply]
    _ = _ := by
      simp only [hp, pairEval, tripleEval, column, Finset.sum_add_distrib]
      rw [hSumShift]

private theorem pair_add_left {d : ℕ} (B : Mat d) (u v w : Args d) :
    pairEval B (u + v) w = pairEval B u w + pairEval B v w := by
  simp only [pairEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pair_add_right {d : ℕ} (B : Mat d) (u v w : Args d) :
    pairEval B u (v + w) = pairEval B u v + pairEval B u w := by
  simp only [pairEval, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem pair_sum_left {d : ℕ} (B : Mat d) (w : Fin d → Args d) (v : Args d) :
    pairEval B (fun r => ∑ l : Fin d, w l r) v = ∑ l : Fin d, pairEval B (w l) v := by
  simp only [pairEval, Finset.sum_mul]
  calc
    _ = ∑ r : Fin d, ∑ l : Fin d, ∑ t : Fin d, w l r * v t * B r t :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem pair_sum_right {d : ℕ} (B : Mat d) (u : Args d) (w : Fin d → Args d) :
    pairEval B u (fun t => ∑ l : Fin d, w l t) = ∑ l : Fin d, pairEval B u (w l) := by
  simp only [pairEval, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ r : Fin d, ∑ l : Fin d, ∑ t : Fin d, u r * w l t * B r t :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem contract_pair_left {d : ℕ} (B J : Mat d) (w v : Args d) :
    (∑ l : Fin d, w l * pairEval B (column J l) v) =
      pairEval B (fun r => ∑ l : Fin d, J r l * w l) v := by
  rw [pair_sum_left]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [pairEval, column, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  ring

private theorem contract_pair_right {d : ℕ} (B J : Mat d) (u w : Args d) :
    (∑ l : Fin d, w l * pairEval B u (column J l)) =
      pairEval B u (fun t => ∑ l : Fin d, J t l * w l) := by
  rw [pair_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [pairEval, column, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  ring

private def nativeLeft {d : ℕ} (B : Mat d) (Γ : Slots d) : Slots d :=
  fun k i j => ∑ l : Fin d, Γ l k i * B l j

private def nativeRight {d : ℕ} (B : Mat d) (Γ : Slots d) : Slots d :=
  fun k i j => ∑ l : Fin d, Γ l k j * B i l

private theorem split_transfer {d : ℕ} (J : Mat d) (Γp Γn H : Slots d)
    (hΓ : ∀ r k i : Fin d, (∑ l : Fin d, J r l * Γp l k i) =
      H r k i + ∑ a : Fin d, ∑ b : Fin d, Γn r a b * J a k * J b i)
    (k i : Fin d) :
    (fun r => ∑ l : Fin d, J r l * Γp l k i) =
      (fun r => H r k i) +
        (fun r => ∑ a : Fin d, ∑ b : Fin d, J a k * J b i * Γn r a b) := by
  funext r
  rw [hΓ r k i]
  change H r k i + _ = H r k i + _
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem transferred_left {d : ℕ} (B J : Mat d) (Γp Γn H : Slots d)
    (hΓ : ∀ r k i : Fin d, (∑ l : Fin d, J r l * Γp l k i) =
      H r k i + ∑ a : Fin d, ∑ b : Fin d, Γn r a b * J a k * J b i)
    (k i j : Fin d) :
    (∑ l : Fin d, Γp l k i * pairEval B (column J l) (column J j)) =
      pairEval B (fun r => H r k i) (column J j) +
        tripleEval (nativeLeft B Γn) (column J k) (column J i) (column J j) := by
  rw [contract_pair_left, split_transfer J Γp Γn H hΓ k i, pair_add_left]
  simp only [pair_sum_left]
  congr 1
  unfold tripleEval nativeLeft
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [pairEval, column, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem transferred_right {d : ℕ} (B J : Mat d) (Γp Γn H : Slots d)
    (hΓ : ∀ r k i : Fin d, (∑ l : Fin d, J r l * Γp l k i) =
      H r k i + ∑ a : Fin d, ∑ b : Fin d, Γn r a b * J a k * J b i)
    (k i j : Fin d) :
    (∑ l : Fin d, Γp l k j * pairEval B (column J i) (column J l)) =
      pairEval B (column J i) (fun r => H r k j) +
        tripleEval (nativeRight B Γn) (column J k) (column J i) (column J j) := by
  rw [contract_pair_right, split_transfer J Γp Γn H hΓ k j, pair_add_right]
  simp only [pair_sum_right]
  congr 1
  unfold tripleEval nativeRight
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [column, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private theorem covariant_pullPair
    {d : ℕ} (F : Model d → Model d) (B : Model d → Mat d) (x : Model d)
    (Γp Γn : Slots d) (hF : ContDiffAt ℝ ∞ F x)
    (hB : ∀ r t : Fin d, DifferentiableAt ℝ (fun y => B y r t) (F x))
    (hΓ : ∀ r k i : Fin d, (∑ l : Fin d, coordRows F x r l * Γp l k i) =
      coordSecond F x r k i + ∑ a : Fin d, ∑ b : Fin d, Γn r a b * coordRows F x a k * coordRows F x b i)
    (k i j : Fin d) :
    let pull := fun z i j => pairEval (B (F z)) (column (coordRows F z) i) (column (coordRows F z) j)
    let J := coordRows F x
    let b := B (F x)
    fderiv ℝ (fun z => pull z i j) x (axis d k) -
        (∑ l : Fin d, (Γp l k i * pull x l j + Γp l k j * pull x i l)) =
      tripleEval (fun l r t => derivRows B (F x) l r t - (nativeLeft b Γn l r t + nativeRight b Γn l r t))
        (column J k) (column J i) (column J j) := by
  let J := coordRows F x
  let b := B (F x)
  let dB := derivRows B (F x)
  change fderiv ℝ (fun z => pairEval (B (F z)) (column (coordRows F z) i) (column (coordRows F z) j))
      x (axis d k) -
      (∑ l : Fin d, (Γp l k i * pairEval b (column J l) (column J j) +
        Γp l k j * pairEval b (column J i) (column J l))) =
    tripleEval (fun l r t => dB l r t - (nativeLeft b Γn l r t + nativeRight b Γn l r t))
      (column J k) (column J i) (column J j)
  rw [derivative_of_pullPair F B x hF hB k i j, Finset.sum_add_distrib,
    transferred_left b J Γp Γn (coordSecond F x) hΓ k i j,
    transferred_right b J Γp Γn (coordSecond F x) hΓ k i j]
  simp only [tripleEval, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

open CovariantSobolev
open FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows

open private scalar_chart_pair_smooth scalar_first_chart_row
  from KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
open private tailConnection
  from KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

private theorem eval_pair_sum {d : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (B : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (s t : Args d) (v w : Fin d → V) :
    B ![∑ r : Fin d, s r • v r, ∑ r : Fin d, t r • w r] =
      ∑ r : Fin d, ∑ a : Fin d, s r * t a * B ![v r,w a] := by
  let W := ∑ a : Fin d, t a • w a
  let L := B.toLinearMap ![0, W] (0 : Fin 2)
  have hL (u : V) : L u = B ![u,W] := by
    change B (Function.update ![0,W] 0 u) = _
    apply congrArg B
    funext i
    fin_cases i <;> simp
  change B ![∑ r : Fin d, s r • v r,W] = _
  rw [← hL, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, hL]
  let R := B.toLinearMap ![v r,0] (1 : Fin 2)
  have hR (u : V) : R u = B ![v r,u] := by
    change B (Function.update ![v r,0] 1 u) = _
    apply congrArg B
    funext i
    fin_cases i <;> simp
  rw [← hR, show W = _ from rfl, map_sum]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, hR]
  ring

private theorem eval_triple_sum {d : ℕ} {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V [×3]→L[ℝ] ℝ)
    (s t u : Args d) (v w y : Fin d → V) :
    T ![∑ r : Fin d, s r • v r, ∑ r : Fin d, t r • w r, ∑ r : Fin d, u r • y r] =
      tripleEval (fun a b c => T ![v a,w b,y c]) s t u := by
  have hCons (a b c : V) : Fin.cons a ![b,c] = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  let L : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    T.toMultilinearMap.curryLeft
  have hRead (a b c : V) : L a ![b,c] = T ![a,b,c] := by
    change T (Fin.cons a ![b,c]) = _
    rw [hCons]
  let W := ∑ r : Fin d, t r • w r
  let Y := ∑ r : Fin d, u r • y r
  change T ![∑ r : Fin d, s r • v r,W,Y] = _
  calc
    _ = L (∑ r : Fin d, s r • v r) ![W,Y] := (hRead _ _ _).symm
    _ = ∑ a : Fin d, s a * L (v a) ![W,Y] := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    _ = _ := by
      unfold tripleEval
      refine Finset.sum_congr rfl fun a _ => ?_
      change s a * (L (v a) ![∑ r : Fin d, t r • w r,∑ r : Fin d, u r • y r]) = _
      rw [eval_pair_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hRead]
      ring

private theorem physical_column_coordinates {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (q : M) (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (J : Mat 4) (hJ : IsUnit J.det) (phys : Fin 4 → TangentSpace (𝓡 4) q) :
    let V := fun i : Fin 4 => ∑ r : Fin 4, J r i • chartFrame q z r
    ∃ L : Mat 4, ∀ i : Fin 4, phys i = ∑ j : Fin 4, L j i • V j := by
  let Q : Mat 4 := fun r i => chartVector q (fun _ => phys i) z r
  let L := J⁻¹ * Q
  have hInv : J * L = Q := Matrix.mul_nonsing_inv_cancel_left J Q hJ
  have hRead (r i : Fin 4) : (∑ j : Fin 4, J r j * L j i) = Q r i :=
    congrArg (fun A : Mat 4 => A r i) hInv
  have hQ (i : Fin 4) : (∑ r : Fin 4, Q r i • chartFrame q z r) = phys i :=
    chartFrame_reconstruct q (fun _ => phys i) z hz
  refine ⟨L, fun i => ?_⟩
  calc
    _ = ∑ r : Fin 4, Q r i • chartFrame q z r := (hQ i).symm
    _ = ∑ r : Fin 4, (∑ j : Fin 4, L j i * J r j) • chartFrame q z r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hRead r i]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm

theorem the_original_end_self_dual_first_jet_uses_its_actual_pulled_product_rows :
    ExpectedWholeB2357.{u} := by
  classical
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro β hT hβ side p ht hp
  let T := fun q => (β q).toContinuousMultilinearMap
  let g := S.metricData.metric
  let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let q := ASDGeometry.endPoint G side p hp
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
  let gB := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) side) (n : ℝ) hn
  let Gprod := fun z => timeSpaceBlock 1 (CovariantSobolev.chartMetric gB b (spatial z))
  let dG := derivRows Gprod x
  obtain ⟨F, hFp, hNear, hCoord, hSmooth, hJac, hGram, hDeriv, hZeroOut, hZeroLeft, hZeroRight,
      hSpatial, hTransfer⟩ :=
    the_original_end_product_christoffel_transfers_its_actual_ambient_connection_rows S hGeom hn side p ht hp
  let coord := e ∘ F ∘ parameter
  let y := coord x
  let J := coordRows coord x
  let Γ : Slots 4 := fun l i j => christoffelRows (Gprod x) dG l i j
  let Γn : Slots 4 := fun l k i => CovariantSobolev.christoffel g q y l k i
  let B : Model 4 → Mat 4 := fun z r t => T (e.symm z) ![chartFrame q z r,chartFrame q z t]
  let pull := fun z i j => pairEval (B (coord z)) (column (coordRows coord z) i) (column (coordRows coord z) j)
  let C : Slots 4 := fun k i j => fderiv ℝ (fun z => pull z i j) x (axis 4 k) -
    ∑ l : Fin 4, (Γ l k i * pull x l j + Γ l k j * pull x i l)
  let W : Fin 4 → TangentSpace (𝓡 4) q := chartFrame q y
  let V : Fin 4 → TangentSpace (𝓡 4) q := fun i => ∑ r : Fin 4, J r i • W r
  let A := firstTensor ℝ g D T hT q
  have hA := firstTensor_full_value ℝ g D T hT q
  have hCenter : y = e q := hCoord
  have hy : y ∈ e.target := by
    rw [hCenter]
    exact mem_extChartAt_target q
  have hDiffB (r t : Fin 4) : DifferentiableAt ℝ (fun z => B z r t) (coord x) := by
    have hs := scalar_chart_pair_smooth G T hT q r t
    have hSmoothB := (hs y hy).contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hy)
    exact hSmoothB.differentiableAt (by simp)
  have hNative (l r t : Fin 4) : A ![W l,W r,W t] =
      derivRows B y l r t - (nativeLeft (B y) Γn l r t + nativeRight (B y) Γn l r t) := by
    dsimp only [A, W, Γn]
    rw [hCenter]
    have hRow := scalar_first_chart_row g T hT q l r t
    simpa only [B, derivRows, nativeLeft, nativeRight, tailConnection, smul_eq_mul] using hRow
  have hSlot (k i j : Fin 4) :
      C k i j = tripleEval (fun l r t => A ![W l,W r,W t]) (column J k) (column J i) (column J j) := by
    have h := covariant_pullPair coord B x Γ Γn hSmooth hDiffB hTransfer k i j
    have hRows :
        (fun l r t => derivRows B y l r t - (nativeLeft (B y) Γn l r t + nativeRight (B y) Γn l r t)) =
          (fun l r t => A ![W l,W r,W t]) :=
      funext fun l => funext fun r => funext fun t => (hNative l r t).symm
    exact h.trans (congrArg (fun R => tripleEval R (column J k) (column J i) (column J j)) hRows)
  have hC (k i j : Fin 4) : C k i j = CovariantSobolev.jetAt ℝ g D T 1 q ![V k,V i,V j] := by
    calc
      _ = tripleEval (fun l r t => A ![W l,W r,W t]) (column J k) (column J i) (column J j) := hSlot k i j
      _ = A ![V k,V i,V j] := (eval_triple_sum A (column J k) (column J i) (column J j) W W W).symm
      _ = _ := congrFun hA _
  let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
  obtain ⟨L, hL⟩ := physical_column_coordinates q y hy J hJac phys
  let R : Slots 4 := fun k i j => tripleEval C (column L k) (column L i) (column L j)
  have hR (k i j : Fin 4) :
      R k i j = CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j] := by
    have hRows : C = fun a b c => A ![V a,V b,V c] := by
      funext a b c
      exact (hC a b c).trans (congrFun hA _).symm
    calc
      _ = tripleEval (fun a b c => A ![V a,V b,V c]) (column L k) (column L i) (column L j) :=
        congrArg (fun rows => tripleEval rows (column L k) (column L i) (column L j)) hRows
      _ = A ![∑ a : Fin 4, L a k • V a, ∑ b : Fin 4, L b i • V b, ∑ c : Fin 4, L c j • V c] :=
        (eval_triple_sum A (column L k) (column L i) (column L j) V V V).symm
      _ = A ![phys k,phys i,phys j] := by rw [← hL k, ← hL i, ← hL j]
      _ = _ := congrFun hA _
  have hSigned :=
    (the_same_scalar_self_dual_end_jet_has_its_actual_codifferential_rows S hGeom β hT hβ side p ht hp).2.2
  refine ⟨F, hFp, hNear, hCoord, hSmooth, hJac, hGram, hDeriv, hZeroOut, hZeroLeft, hZeroRight,
    hSpatial, hC, L, hL, hR, ?_⟩
  change let σ := ASDGeometry.endTimeSign side
      let aDt := fun i : Fin 3 => R 0 0 i.succ
      let yJet := fun j i : Fin 3 => R j.succ 0 i.succ
      let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1,yJet 2 0 - yJet 0 2,yJet 0 1 - yJet 1 0]
      let div := -(∑ i : Fin 3, yJet i i)
      let δ := fun i : Fin 4 => -(∑ j : Fin 4, R j j i)
      δ 0 = -div ∧ (∀ i : Fin 3, δ i.succ = -(aDt i - σ * rot i)) ∧
        (∑ i : Fin 4, δ i ^ 2) = (∑ i : Fin 3, (aDt i - σ * rot i) ^ 2) + div ^ 2
  have hRows : R = fun k i j => CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j] :=
    funext fun k => funext fun i => funext (hR k i)
  rw [hRows]
  exact hSigned

end KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualFirstJetUsesItsActualPulledProductRows
