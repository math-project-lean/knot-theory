import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisMetricHasItsActualNormalizedCell
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000


namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCellHasItsActualCodifferentialDefect
universe u

def ExpectedWholeB2308 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let Γ₀ := originalCoverChristoffelLinear gc;
    let tan := fun (x v : E) => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
    let h := fun (x v w : E) => gc.tensor x (tan x v) (tan x w);
    ∃ σ : E → ℝ,
      ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, σ x = 1 ∨ σ x = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
          then (1 : ℝ) else -1) ∧
      ∀ (x₀ : E), x₀ ∈ U → ∀ ε : ℝ, 0 < ε →
        ∃ (W : Set E) (A : E → E →L[ℝ] E) (A₀ : E ≃L[ℝ] E) (lo hi L : ℝ),
          let f := fun (i : Fin 4) (x : E) => A x (b i);
          let Γ := fun (i j k : Fin 4) (x : E) =>
            h x (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x);
          let z := fun y : E => x₀ + A₀ y;
          let V := z ⁻¹' W;
          let B := fun y : E => A₀.symm.toContinuousLinearMap.comp (A (z y));
          IsOpen W ∧ x₀ ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
          ContDiffOn ℝ ∞ A U ∧ A₀.toContinuousLinearMap = A x₀ ∧
          (∀ x ∈ closure W, ∀ i j : Fin 4, h x (f i x) (f j x) = if i = j then 1 else 0) ∧
          (∀ x ∈ closure W, 0 < σ x * LinearMap.det (A x).toLinearMap) ∧
          (∀ y ∈ V, ‖B y - ContinuousLinearMap.id ℝ E‖ < ε) ∧
          0 < lo ∧ lo ≤ hi ∧ 0 ≤ L ∧
          (∀ x ∈ closure W, lo ≤ ρ x ∧ ρ x ≤ hi) ∧
          (∀ x ∈ closure W, ∀ i j k : Fin 4, |Γ i j k x| ≤ L) ∧
          (∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
            ContDiffOn ℝ ∞ lift U →
            (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
            (∀ q : P, ASDGeometry.hodgeAt G S.metricData.metric q (β q) = β q) →
            ∀ x ∈ W, ∀ i : Fin 6,
              lift x ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x] =
                lift x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]) ∧
          ∀ (α : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) (Q : Set E),
            ContDiffOn ℝ ∞ α U → IsCompact Q → Q ⊆ W →
            (∀ x ∈ U, x ∉ Q → α x = 0) →
            (∀ x ∈ W, ∀ i : Fin 6,
              α x ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x] =
                α x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]) →
            let row := fun (x u v w : E) =>
              fderiv ℝ (fun y => α y ![v,w]) x u -
                α x ![Γ₀ x u v,w] - α x ![v,Γ₀ x u w];
            let form := fun (i j : Fin 4) (y : E) => if z y ∈ U then
              α (z y) ![f i (z y),f j (z y)] else 0;
            let Df := fun y : E => (WithLp.toLp 2 (fun i : Fin 4 => if z y ∈ U then
              -(∑ j : Fin 4, row (z y) (f j (z y)) (f j (z y)) (f i (z y))) else 0) : E);
            (∀ i j, ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
              tsupport (form i j) ⊆ V) ∧
            (∀ y i j, form j i y = -form i j y) ∧
            (∀ (y : E) (i : Fin 6),
              form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) y =
                form (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
                  (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) y) ∧
            ContDiff ℝ ∞ Df ∧ HasCompactSupport Df ∧ tsupport Df ⊆ V ∧
            (∀ y ∈ V, ∀ i j k : Fin 4,
              row (z y) (f i (z y)) (f j (z y)) (f k (z y)) =
                fderiv ℝ (form j k) y (B y (b i)) -
                  ∑ l : Fin 4,
                    (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y)) ∧
            let part := fun (i : Fin 4) (y : E) =>
              -(∑ j : Fin 4, fderiv ℝ (form j i) y (b j));
            let formSquare := fun y : E => ∑ k : Fin 6,
              (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) y) ^ 2;
            let jetSquare := fun y : E => ∑ j : Fin 4, ∑ k : Fin 6,
              (fderiv ℝ
                (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) y (b j)) ^ 2;
            ∀ y : E, (∑ i : Fin 4, (Df y i - part i y) ^ 2) ≤
              (128 * ε ^ 2) * jetSquare y + (2048 * L ^ 2) * formSquare y


open private extend_cell_zero from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect
open private normalized_defect_bound from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect


set_option synthInstance.maxHeartbeats 250000

private abbrev E4 := Model 4
private abbrev b4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev Form := E4 [⋀^Fin 2]→L[ℝ] ℝ

private def pairRead : Form →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E4) ℝ
  let last : (E4 →L[ℝ] (E4 [×1]→L[ℝ] ℝ)) →ₗᵢ[ℝ] (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ E4 ℝ).toLinearIsometry.postcomp
  last.toContinuousLinearMap.comp
    (curry.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ))

private theorem pairRead_apply (a : Form) (u v : E4) : pairRead a u v = a ![u,v] := by
  change a (Fin.cons u (Fin.snoc (0 : Fin 0 → E4) v)) = a ![u,v]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pair_swap (a : Form) (u v : E4) : a ![v,u] = -a ![u,v] := by
  have h : (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ a.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)

private theorem moving_pair_derivative
    (α : E4 → Form) (v w : E4 → E4) (x u : E4)
    (ha : DifferentiableAt ℝ α x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun t => α t ![v t,w t]) x u =
      (fderiv ℝ α x u) ![v x,w x] +
        α x ![fderiv ℝ v x u,w x] + α x ![v x,fderiv ℝ w x u] := by
  let Y : Fin 2 → E4 → E4 := ![v,w]
  have hY (i : Fin 2) : DifferentiableAt ℝ (Y i) x := by
    fin_cases i
    · exact hv
    · exact hw
  have hRead (t : E4) : (fun i : Fin 2 => Y i t) = ![v t,w t] := by
    funext i
    fin_cases i <;> rfl
  have hZero (z : E4) : Function.update ![v x,w x] (0 : Fin 2) z = ![z,w x] := by
    funext i
    fin_cases i <;> simp
  have hOne (z : E4) : Function.update ![v x,w x] (1 : Fin 2) z = ![v x,z] := by
    funext i
    fin_cases i <;> simp
  have hYZero : Y 0 = v := rfl
  have hYOne : Y 1 = w := rfl
  have h := fderiv_continuousAlternatingMap_apply_apply (f := α) (g := Y) ha hY u
  simpa only [hRead, Fin.sum_univ_two, hYZero, hYOne, hZero, hOne, add_assoc] using h

private theorem fixed_pair_derivative (α : E4 → Form) (x u v w : E4)
    (ha : DifferentiableAt ℝ α x) :
    fderiv ℝ (fun t => α t ![v,w]) x u = (fderiv ℝ α x u) ![v,w] := by
  simpa [← pairRead_apply] using
    (moving_pair_derivative α (fun _ => v) (fun _ => w) x u ha
      (differentiableAt_const v) (differentiableAt_const w))

private theorem frame_expansion (H : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (A : E4 →L[ℝ] E4)
    (hON : ∀ i j : Fin 4, H (A (b4 i)) (A (b4 j)) = if i = j then 1 else 0)
    (hDet : A.toLinearMap.det ≠ 0) (v : E4) :
    v = ∑ l : Fin 4, H v (A (b4 l)) • A (b4 l) := by
  have hKer : LinearMap.ker A.toLinearMap = ⊥ := by
    by_contra h
    exact hDet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hSurj : Surjective A.toLinearMap :=
    LinearMap.surjective_of_injective
      (LinearMap.ker_eq_bot.mp hKer)
  obtain ⟨a, rfl⟩ := hSurj v
  change A a = ∑ l : Fin 4, H (A a) (A (b4 l)) • A (b4 l)
  have ha : A a = ∑ l : Fin 4, (b4.toBasis.repr a l) • A (b4 l) := by
    have hh := congrArg A (b4.toBasis.sum_repr a).symm
    simpa only [map_sum, map_smul, OrthonormalBasis.coe_toBasis] using hh
  have hRead (l : Fin 4) : H (A a) (A (b4 l)) = b4.toBasis.repr a l := by
    rw [ha, map_sum]
    simp only [sum_apply, map_smul, smul_apply,
      smul_eq_mul, hON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [hRead] using ha

private theorem ordered_axis_row (g : SmoothMetric (n := 4) E4) (x : E4)
    (α : E4 → Form) (A : E4 → E4 →L[ℝ] E4)
    (ha : DifferentiableAt ℝ α x)
    (hA : DifferentiableAt ℝ A x)
    (hON : ∀ i j : Fin 4, originalCoverMetricLinear g x (A x (b4 i)) (A x (b4 j)) =
      if i = j then 1 else 0)
    (hDet : (A x).toLinearMap.det ≠ 0) :
    let f := fun (i : Fin 4) (t : E4) => A t (b4 i)
    let Γ₀ := originalCoverChristoffelLinear g
    let Γ := fun (i j k : Fin 4) =>
      originalCoverMetricLinear g x
        (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x)
    ∀ i j k : Fin 4,
      fderiv ℝ (fun t => α t ![f j x,f k x]) x (f i x) -
        α x ![Γ₀ x (f i x) (f j x),f k x] -
        α x ![f j x,Γ₀ x (f i x) (f k x)] =
      fderiv ℝ (fun t => α t ![f j t,f k t]) x (f i x) -
        ∑ l : Fin 4,
          (Γ i j l * α x ![f l x,f k x] + Γ i k l * α x ![f j x,f l x]) := by
  intro f Γ₀ Γ i j k
  let w (a : Fin 4) := fderiv ℝ (f a) x (f i x) + Γ₀ x (f i x) (f a x)
  have hExpand (a : Fin 4) : w a = ∑ l : Fin 4, Γ i a l • f l x :=
    frame_expansion (originalCoverMetricLinear g x) (A x) hON hDet (w a)
  have hdiff (l : Fin 4) : DifferentiableAt ℝ (f l) x :=
    hA.clm_apply (differentiableAt_const (b4 l))
  have hSlot1 (v : E4) :
      α x ![w j,v] = ∑ l : Fin 4, Γ i j l * α x ![f l x,v] := by
    simp only [← pairRead_apply]
    rw [hExpand j, map_sum, sum_apply]
    simp [map_smul, smul_eq_mul]
  have hSlot2 (v : E4) :
      α x ![v,w k] = ∑ l : Fin 4, Γ i k l * α x ![v,f l x] := by
    simp only [← pairRead_apply]
    rw [hExpand k, map_sum]
    simp [map_smul, smul_eq_mul]
  rw [fixed_pair_derivative α x (f i x) (f j x) (f k x) ha,
    moving_pair_derivative α (f j) (f k) x (f i x) ha (hdiff j) (hdiff k),
    Finset.sum_add_distrib, ← hSlot1, ← hSlot2]
  simp only [w, ← pairRead_apply, map_add, add_apply]
  ring



private theorem axis_cell_defect
    (g : SmoothMetric (n := 4) E4) (U W : Set E4) (A : E4 → E4 →L[ℝ] E4)
    (A₀ : E4 ≃L[ℝ] E4) (x₀ : E4) (ε L : ℝ) (α : E4 → Form) (Q : Set E4)
    (hU : IsOpen U) (hWU : W ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hα : ContDiffOn ℝ ∞ α U)
    (hQ : IsCompact Q) (hQW : Q ⊆ W) (hZero : ∀ x ∈ U, x ∉ Q → α x = 0)
    (hε : 0 < ε) (hL : 0 ≤ L)
    (hON : ∀ x ∈ W, ∀ i j : Fin 4,
      originalCoverMetricLinear g x (A x (b4 i)) (A x (b4 j)) = if i = j then 1 else 0)
    (hDet : ∀ x ∈ W, (A x).toLinearMap.det ≠ 0) :
    let f := fun (i : Fin 4) (x : E4) => A x (b4 i)
    let Γ₀ := originalCoverChristoffelLinear g
    let Γ := fun (i j k : Fin 4) (x : E4) =>
      originalCoverMetricLinear g x
        (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x)
    let z := fun y : E4 => x₀ + A₀ y
    let V := z ⁻¹' W
    let B := fun y : E4 => A₀.symm.toContinuousLinearMap.comp (A (z y))
    ∀ (_hB : ∀ y ∈ V, ‖B y - ContinuousLinearMap.id ℝ E4‖ < ε)
      (_hΓ : ∀ x ∈ W, ∀ i j k : Fin 4, |Γ i j k x| ≤ L)
      (_hSD : ∀ x ∈ W, ∀ i : Fin 6,
        α x ![f (ASDGeometry.pairFirst i) x,f (ASDGeometry.pairSecond i) x] =
          α x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
            f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]),
      let row := fun (x u v w : E4) =>
        fderiv ℝ (fun y => α y ![v,w]) x u - α x ![Γ₀ x u v,w] - α x ![v,Γ₀ x u w]
      let form := fun (i j : Fin 4) (y : E4) =>
        if z y ∈ U then α (z y) ![f i (z y),f j (z y)] else 0
      let Df := fun y : E4 => (WithLp.toLp 2 (fun i : Fin 4 => if z y ∈ U then
        -(∑ j : Fin 4, row (z y) (f j (z y)) (f j (z y)) (f i (z y))) else 0) : E4)
      (∀ i j, ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
        tsupport (form i j) ⊆ V) ∧
      (∀ y i j, form j i y = -form i j y) ∧
      (∀ (y : E4) (i : Fin 6),
        form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) y =
          form (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) y) ∧
      ContDiff ℝ ∞ Df ∧ HasCompactSupport Df ∧ tsupport Df ⊆ V ∧
      (∀ y ∈ V, ∀ i j k : Fin 4,
        row (z y) (f i (z y)) (f j (z y)) (f k (z y)) =
          fderiv ℝ (form j k) y (B y (b4 i)) -
            ∑ l : Fin 4,
              (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y)) ∧
      let part := fun (i : Fin 4) (y : E4) => -(∑ j : Fin 4, fderiv ℝ (form j i) y (b4 j))
      let formSquare := fun y : E4 => ∑ k : Fin 6,
        (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) y) ^ 2
      let jetSquare := fun y : E4 => ∑ j : Fin 4, ∑ k : Fin 6,
        (fderiv ℝ (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) y (b4 j)) ^ 2
      ∀ y : E4, (∑ i : Fin 4, (Df y i - part i y) ^ 2) ≤
        (128 * ε ^ 2) * jetSquare y + (2048 * L ^ 2) * formSquare y := by
  classical
  intro f Γ₀ Γ z V B hB hΓ hSD row form Df
  let T := z ⁻¹' U
  let back := fun x : E4 => A₀.symm (x - x₀)
  let K := back '' Q
  have hZ : ContDiff ℝ ∞ z := contDiff_const.add A₀.toContinuousLinearMap.contDiff
  have hT : IsOpen T := hU.preimage hZ.continuous
  have hVT : V ⊆ T := preimage_mono hWU
  have hK : IsCompact K := hQ.image (A₀.symm.continuous.comp (continuous_id.sub continuous_const))
  have hRight (x : E4) : z (back x) = x := by
    change x₀ + A₀ (A₀.symm (x - x₀)) = x
    rw [A₀.apply_symm_apply]
    abel
  have hLeft (y : E4) : back (z y) = y := by
    change A₀.symm (x₀ + A₀ y - x₀) = y
    rw [show x₀ + A₀ y - x₀ = A₀ y by abel, A₀.symm_apply_apply]
  have hKmem (y : E4) : y ∈ K ↔ z y ∈ Q := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hRight]
    · intro hy
      exact ⟨z y, hy, hLeft y⟩
  have hKV : K ⊆ V := by
    intro y hy
    exact hQW ((hKmem y).mp hy)
  have hFSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (f i) U := hA.clm_apply contDiffOn_const
  have hαDer : ContDiffOn ℝ ∞ (fderiv ℝ α) U := by
    intro x hx
    exact ((((hα x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp))).contDiffWithinAt
  have hADiff (x : E4) (hx : x ∈ U) : DifferentiableAt ℝ A x :=
    ((hA x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hαDiff (x : E4) (hx : x ∈ U) : DifferentiableAt ℝ α x :=
    ((hα x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hOffα (x : E4) (hx : x ∈ U) (hX : x ∉ Q) : α =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hx, hQ.isClosed.isOpen_compl.mem_nhds hX] with t ht htQ
    exact hZero t ht htQ
  let rawForm (i j : Fin 4) (x : E4) := α x ![f i x,f j x]
  let rawD (x : E4) : E4 :=
    WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, row x (f j x) (f j x) (f i x)))
  have hPairSmooth : ContDiff ℝ ∞ (fun a : Form => pairRead a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form)
      (F := E4 →L[ℝ] E4 →L[ℝ] ℝ) pairRead
  have hRawForm (i j : Fin 4) : ContDiffOn ℝ ∞ (rawForm i j) U := by
    simpa only [rawForm, Function.comp_apply, pairRead_apply] using
      ((hPairSmooth.comp_contDiffOn hα).clm_apply (hFSmooth i)).clm_apply (hFSmooth j)
  have hRawDSmooth : ContDiffOn ℝ ∞ rawD U := by
    refine (contDiffOn_piLp 2).2 fun i => ?_
    change ContDiffOn ℝ ∞ (fun x =>
      -(∑ j : Fin 4, row x (f j x) (f j x) (f i x))) U
    apply ContDiffOn.neg
    refine ContDiffOn.sum fun j _ => ?_
    let γ (a c : Fin 4) := fun x => Γ₀ x (f a x) (f c x)
    have hγ (a c : Fin 4) : ContDiffOn ℝ ∞ (γ a c) U := by
      have hΓ₀ : ContDiffOn ℝ ∞ Γ₀ U := (original_cover_christoffel_linear_smooth g).contDiffOn
      exact (hΓ₀.clm_apply (hFSmooth a)).clm_apply (hFSmooth c)
    refine ContDiffOn.congr (f := fun x => pairRead (fderiv ℝ α x (f j x)) (f j x) (f i x) -
      pairRead (α x) (γ j j x) (f i x) - pairRead (α x) (f j x) (γ j i x)) ?_ ?_
    · have hαj := hαDer.clm_apply (hFSmooth j)
      have hPairj := hPairSmooth.comp_contDiffOn hαj
      have h1 := (hPairj.clm_apply (hFSmooth j)).clm_apply (hFSmooth i)
      have h2 := ((hPairSmooth.comp_contDiffOn hα).clm_apply (hγ j j)).clm_apply (hFSmooth i)
      have h3 := ((hPairSmooth.comp_contDiffOn hα).clm_apply (hFSmooth j)).clm_apply (hγ j i)
      exact (h1.sub h2).sub h3
    · intro x hx
      simp only [row, γ, pairRead_apply, fixed_pair_derivative α x _ _ _ (hαDiff x hx)]
  have hRawDZero (x : E4) (hx : x ∈ U) (hq : x ∉ Q) : rawD x = 0 := by
    have hDer : fderiv ℝ α x = 0 := by
      rw [(hOffα x hx hq).fderiv_eq]
      exact fderiv_const_apply (0 : Form)
    ext i
    change -(∑ j : Fin 4, row x (f j x) (f j x) (f i x)) = 0
    simp [row, fixed_pair_derivative α x _ _ _ (hαDiff x hx), hDer, hZero x hx hq]
  have hFormEq (i j : Fin 4) : form i j = T.indicator (rawForm i j ∘ z) := by
    funext y
    by_cases hy : z y ∈ U
    · rw [Set.indicator_of_mem (show y ∈ T from hy)]
      simp only [form, ite_eq_left hy, Function.comp_apply, rawForm]
    · rw [Set.indicator_of_notMem (show y ∉ T from hy)]
      simp only [form, ite_eq_right hy]
  have hDEq : Df = T.indicator (rawD ∘ z) := by
    funext y
    by_cases hy : z y ∈ U
    · rw [Set.indicator_of_mem (show y ∈ T from hy)]
      ext i
      change (if z y ∈ U then -(∑ j : Fin 4, row (z y)
        (f j (z y)) (f j (z y)) (f i (z y))) else 0) = _
      rw [ite_eq_left hy]
      rfl
    · rw [Set.indicator_of_notMem (show y ∉ T from hy)]
      ext i
      change (if z y ∈ U then -(∑ j : Fin 4, row (z y)
        (f j (z y)) (f j (z y)) (f i (z y))) else 0) = 0
      rw [ite_eq_right hy]
  have hForm (i j : Fin 4) : ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
      tsupport (form i j) ⊆ K := by
    rw [hFormEq]
    apply extend_cell_zero T K hT hK (hKV.trans hVT) (rawForm i j ∘ z)
      ((hRawForm i j).comp hZ.contDiffOn (fun _ hx => hx))
    intro y hy hyK
    simp [rawForm, hZero (z y) hy (fun hyQ => hyK ((hKmem y).mpr hyQ))]
  have hDf : ContDiff ℝ ∞ Df ∧ HasCompactSupport Df ∧ tsupport Df ⊆ K := by
    rw [hDEq]
    exact extend_cell_zero T K hT hK (hKV.trans hVT) (rawD ∘ z)
      (hRawDSmooth.comp hZ.contDiffOn (fun _ hy => hy))
      (fun y hy hyK => hRawDZero (z y) hy (fun hyQ => hyK ((hKmem y).mpr hyQ)))
  have hFormOut (y : E4) (hy : y ∉ K) (i j : Fin 4) : form i j y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy ((hForm i j).2.2 h))
  have hSkew (y : E4) (i j : Fin 4) : form j i y = -form i j y := by
    by_cases hy : z y ∈ U
    · simpa only [form, ite_eq_left hy] using pair_swap (α (z y)) (f i (z y)) (f j (z y))
    · simp only [form, ite_eq_right hy, neg_zero]
  have hOrdered (y : E4) (hy : y ∈ V) (i j k : Fin 4) :
      row (z y) (f i (z y)) (f j (z y)) (f k (z y)) =
        fderiv ℝ (form j k) y (B y (b4 i)) -
          ∑ l : Fin 4,
            (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y) := by
    have hzy : z y ∈ U := hVT hy
    have hnear : form j k =ᶠ[𝓝 y] rawForm j k ∘ z := by
      filter_upwards [hT.mem_nhds hzy] with t ht
      have ht' : z t ∈ U := ht
      simp only [form, ite_eq_left ht', Function.comp_apply, rawForm]
    have hzDer : HasFDerivAt z A₀.toContinuousLinearMap y :=
      A₀.toContinuousLinearMap.hasFDerivAt.const_add x₀
    have hRawAt := (hRawForm j k (z y) hzy).contDiffAt (hU.mem_nhds hzy)
    have hRawDiff : DifferentiableAt ℝ (rawForm j k) (z y) := hRawAt.differentiableAt (by simp)
    have hChain := hRawDiff.hasFDerivAt.comp y hzDer
    have hRead : fderiv ℝ (form j k) y (B y (b4 i)) =
      fderiv ℝ (rawForm j k) (z y) (f i (z y)) := by
      rw [hnear.fderiv_eq, hChain.fderiv]
      simp [B, f]
    rw [hRead]
    simpa only [form, ite_eq_left hzy, row, rawForm, f, Γ, Γ₀] using
      ordered_axis_row g (z y) α A (hαDiff _ hzy) (hADiff _ hzy) (hON _ hy) (hDet _ hy) i j k
  refine ⟨fun i j => ⟨(hForm i j).1, (hForm i j).2.1, (hForm i j).2.2.trans hKV⟩,
    hSkew, ?_, hDf.1, hDf.2.1, hDf.2.2.trans hKV, hOrdered, ?_⟩
  · intro y i
    by_cases hy : y ∈ V
    · have hzy : z y ∈ U := hVT hy
      simpa only [form, ite_eq_left hzy] using hSD (z y) hy i
    · have hyK : y ∉ K := fun h => hy (hKV h)
      simp only [hFormOut y hyK]
  · intro part formSquare jetSquare y
    by_cases hy : y ∈ V
    · have hzy : z y ∈ U := hVT hy
      have hDRow (i : Fin 4) :
          Df y i = -(∑ j : Fin 4, fderiv ℝ (form j i) y (B y (b4 j))) +
            ∑ j : Fin 4, ∑ k : Fin 4,
              (Γ j j k (z y) * form k i y + Γ j i k (z y) * form j k y) := by
        change (if z y ∈ U then -(∑ j : Fin 4, row (z y)
          (f j (z y)) (f j (z y)) (f i (z y))) else 0) = _
        rw [ite_eq_left hzy]
        simp_rw [hOrdered y hy, Finset.sum_sub_distrib]
        ring
      simp_rw [hDRow]
      have hJSkew (i j : Fin 4) : fderiv ℝ (form j i) y = -fderiv ℝ (form i j) y := by
        rw [show form j i = -(form i j) from funext fun t => hSkew t i j]
        exact fderiv_neg
      exact normalized_defect_bound (fun i j => form i j y) (fun i j => fderiv ℝ (form i j) y)
        (B y) (fun i j k => Γ i j k (z y)) ε L hε.le hL (hB y hy).le (hΓ (z y) hy)
        (hSkew y) hJSkew
    · have hyK : y ∉ K := fun h => hy (hKV h)
      have hfderiv (i j : Fin 4) : fderiv ℝ (form i j) y = 0 := by
        have he : form i j =ᶠ[𝓝 y] (fun _ => 0) := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with t ht
          exact hFormOut t ht i j
        rw [he.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      have hDz : Df y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hyK (hDf.2.2 h))
      simp [part, formSquare, jetSquare, hFormOut y hyK, hfderiv, hDz]



set_option linter.style.haveILetI false in
/-- The actual normalized axis cell supplies its smooth original scalar jet defect. -/
theorem the_original_scalar_axis_cell_has_its_actual_codifferential_defect :
    ExpectedWholeB2308.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E b F hG s C U D φ j ρ gc Γ₀ tan h
  obtain ⟨σ, hSmooth, hSign, hRead, hCell⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalScalarAxisMetricHasItsActualNormalizedCell.the_original_scalar_axis_metric_has_its_actual_normalized_cell S hG s
  refine ⟨σ, hSmooth, hSign, hRead, ?_⟩
  intro x₀ hx₀ ε hε
  obtain ⟨W, A, A₀, lo, hi, L, hW, hxW, hCompact, hWU, hA, hA₀,
    hOrtho, hOrient, hPhysicalB, hLo, hHi, hL, hDensity, hΓ, hLift⟩ := hCell x₀ hx₀ ε hε
  have hB : ∀ y ∈ (fun y : E => x₀ + A₀ y) ⁻¹' W,
      ‖A₀.symm.toContinuousLinearMap.comp (A (x₀ + A₀ y)) -
        ContinuousLinearMap.id ℝ E‖ < ε :=
    fun y hy => hPhysicalB (x₀ + A₀ y) (subset_closure hy)
  refine ⟨W, A, A₀, lo, hi, L, hW, hxW, hCompact, hWU, hA, hA₀,
    hOrtho, hOrient, hB, hLo, hHi, hL, hDensity, hΓ, hLift, ?_⟩
  intro α Q hα hQ hQW hZero hSD
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  exact axis_cell_defect gc U W A A₀ x₀ ε L α Q hU (subset_closure.trans hWU) hA hα hQ hQW
    hZero hε hL
    (fun x hx i j => by
      rw [original_cover_metric_linear_value]
      exact hOrtho x (subset_closure hx) i j)
    (fun x hx hd => by
      have hp := hOrient x (subset_closure hx)
      rw [hd, mul_zero] at hp
      exact (lt_irrefl 0) hp)
    hB (fun x hx => hΓ x (subset_closure hx)) hSD


end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCellHasItsActualCodifferentialDefect

end
