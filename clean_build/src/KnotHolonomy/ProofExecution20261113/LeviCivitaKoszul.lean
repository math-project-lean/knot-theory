import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import Mathlib.Geometry.Manifold.VectorField.LieBracket

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "LC_KOSZUL:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.ChartLeviCivita
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The native bracket's pulled-back field agrees locally with the original
chart push-forward, on the actual target of the chart selected at q. -/
theorem native_pullback_eventuallyEq_chartVector (q : M)
    (X : VectorField (n := n) (M := M)) :
    _root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
      (extChartAt (𝓡 n) q).symm X (Set.range (𝓡 n)) =ᶠ[
        nhds ((extChartAt (𝓡 n) q) q)] chartVector q X := by
  let e := extChartAt (𝓡 n) q
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz] with z hz'
  dsimp only [_root_.VectorField.mpullbackWithin_apply, chartVector]
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz'
  apply hi.inverse_apply_eq.mpr
  symm
  have hc := congrArg (fun f => f (X (e.symm z)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz')
  change (mfderivWithin 𝓘(ℝ, Model n) (𝓡 n) e.symm (Set.range (𝓡 n)) z)
    ((mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (e.symm z)) (X (e.symm z))) = X (e.symm z)
  dsimp only [e] at hc ⊢
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  convert! hc using 1

run_cmd Lean.logInfo "LC_KOSZUL:PULLBACK_NOT_PASS"

/-- The literal finite chart expression for the original metric pairing. -/
def chartPair (g : SmoothMetric (n := n) M) (q : M)
    (Y Z : VectorField (n := n) (M := M)) (z : Model n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    chartMetric g q z i j * (chartVector q Y z) i * (chartVector q Z z) j

theorem chartPair_eq (g : SmoothMetric (n := n) M) (q : M)
    (Y Z : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    chartPair g q Y Z z =
      g.tensor ((extChartAt (𝓡 n) q).symm z)
        (Y ((extChartAt (𝓡 n) q).symm z))
        (Z ((extChartAt (𝓡 n) q).symm z)) := by
  rw [chartPair, chartMetric_bilinear,
    chartFrame_reconstruct q Y z hz, chartFrame_reconstruct q Z z hz]

theorem chartPair_differentiableAt (g : SmoothMetric (n := n) M) (q : M)
    (Y Z : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    DifferentiableAt ℝ (chartPair g q Y Z) ((extChartAt (𝓡 n) q) q) := by
  let e := extChartAt (𝓡 n) q
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hG (i j : Fin n) : DifferentiableAt ℝ (fun z => chartMetric g q z i j) (e q) :=
    ((chartMetric_smooth g q i j).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)).differentiableAt (by simp)
  have hY' := chartVector_differentiableAt q Y hY
  have hZ' := chartVector_differentiableAt q Z hZ
  unfold chartPair
  apply DifferentiableAt.fun_sum
  intro i hi
  apply DifferentiableAt.fun_sum
  intro j hj
  exact ((hG i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ hY')).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp _ hZ')

/-- The chart expansion differentiates by the ordinary finite product rule. -/
theorem chartPair_fderiv (g : SmoothMetric (n := n) M) (q : M)
    (Y Z : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (v : Model n) :
    fderiv ℝ (chartPair g q Y Z) ((extChartAt (𝓡 n) q) q) v =
      ∑ i : Fin n, ∑ j : Fin n,
        ((fderiv ℝ (fun z => chartMetric g q z i j)
            ((extChartAt (𝓡 n) q) q) v *
            (chartVector q Y ((extChartAt (𝓡 n) q) q)) i +
          chartMetric g q ((extChartAt (𝓡 n) q) q) i j *
            (fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q) v) i) *
          (chartVector q Z ((extChartAt (𝓡 n) q) q)) j +
         chartMetric g q ((extChartAt (𝓡 n) q) q) i j *
          (chartVector q Y ((extChartAt (𝓡 n) q) q)) i *
            (fderiv ℝ (chartVector q Z) ((extChartAt (𝓡 n) q) q) v) j) := by
  let e := extChartAt (𝓡 n) q
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hG (i j : Fin n) : DifferentiableAt ℝ (fun z => chartMetric g q z i j) (e q) :=
    ((chartMetric_smooth g q i j).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)).differentiableAt (by simp)
  have hY' := chartVector_differentiableAt q Y hY
  have hZ' := chartVector_differentiableAt q Z hZ
  have hy (i : Fin n) : DifferentiableAt ℝ (fun z => (chartVector q Y z) i) (e q) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ hY'
  have hz' (j : Fin n) : DifferentiableAt ℝ (fun z => (chartVector q Z z) j) (e q) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp _ hZ'
  have hyf (i : Fin n) :
      fderiv ℝ (fun z => (chartVector q Y z) i) (e q) v =
        (fderiv ℝ (chartVector q Y) (e q) v) i := by
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ chartVector q Y) (e q) v = _
    rw [fderiv_comp (e q) (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hY',
      (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
    rfl
  have hzf (j : Fin n) :
      fderiv ℝ (fun z => (chartVector q Z z) j) (e q) v =
        (fderiv ℝ (chartVector q Z) (e q) v) j := by
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ chartVector q Z) (e q) v = _
    rw [fderiv_comp (e q) (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt hZ',
      (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv]
    rfl
  unfold chartPair
  rw [fderiv_fun_sum]
  · simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fderiv_fun_sum]
    · simp only [sum_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [fderiv_fun_mul (c := fun z => chartMetric g q z i j * (chartVector q Y z) i)
        (d := fun z => (chartVector q Z z) j) ((hG i j).mul (hy i)) (hz' j),
        fderiv_fun_mul (c := fun z => chartMetric g q z i j)
        (d := fun z => (chartVector q Y z) i) (hG i j) (hy i)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hyf i, hzf j]
      ring
    · intro j hj
      exact ((hG i j).mul (hy i)).mul (hz' j)
  · intro i hi
    apply DifferentiableAt.fun_sum
    intro j hj
    exact ((hG i j).mul (hy i)).mul (hz' j)

run_cmd Lean.logInfo "LC_KOSZUL:PAIR_EXPANSION_NOT_PASS"

omit [IsManifold (𝓡 n) ∞ M] in
/-- Algebraic consumer only: the two hypotheses must still be proved for the
actual chart formula, with the intended pointwise regularity assumptions. -/
theorem koszul_of_compatibility_and_torsion
    (g : SmoothMetric (n := n) M) (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (h1 : mvfderiv (𝓡 n) (fun p => g.tensor p (Y p) (Z p)) q (X q) =
      g.tensor q (leviCivitaFormula g Y X q) (Z q) +
      g.tensor q (Y q) (leviCivitaFormula g Z X q))
    (h2 : mvfderiv (𝓡 n) (fun p => g.tensor p (Z p) (X p)) q (Y q) =
      g.tensor q (leviCivitaFormula g Z Y q) (X q) +
      g.tensor q (Z q) (leviCivitaFormula g X Y q))
    (h3 : mvfderiv (𝓡 n) (fun p => g.tensor p (X p) (Y p)) q (Z q) =
      g.tensor q (leviCivitaFormula g X Z q) (Y q) +
      g.tensor q (X q) (leviCivitaFormula g Y Z q))
    (t1 : leviCivitaFormula g Z X q - leviCivitaFormula g X Z q =
      _root_.VectorField.mlieBracket (𝓡 n) X Z q)
    (t2 : leviCivitaFormula g X Y q - leviCivitaFormula g Y X q =
      _root_.VectorField.mlieBracket (𝓡 n) Y X q)
    (t3 : leviCivitaFormula g Y Z q - leviCivitaFormula g Z Y q =
      _root_.VectorField.mlieBracket (𝓡 n) Z Y q) :
    g.tensor q (leviCivitaFormula g Y X q) (Z q) =
      (mvfderiv (𝓡 n) (fun p => g.tensor p (Y p) (Z p)) q (X q) +
       mvfderiv (𝓡 n) (fun p => g.tensor p (Z p) (X p)) q (Y q) -
       mvfderiv (𝓡 n) (fun p => g.tensor p (X p) (Y p)) q (Z q) -
       g.tensor q (Y q) (_root_.VectorField.mlieBracket (𝓡 n) X Z q) -
       g.tensor q (Z q) (_root_.VectorField.mlieBracket (𝓡 n) Y X q) +
       g.tensor q (X q) (_root_.VectorField.mlieBracket (𝓡 n) Z Y q)) / 2 := by
  rw [← t1, ← t2, ← t3]
  simp only [map_sub]
  have s1 := g.symmetric q (Y q) (leviCivitaFormula g Z X q)
  have s2 := g.symmetric q (Z q) (leviCivitaFormula g Y X q)
  have s3 := g.symmetric q (X q) (leviCivitaFormula g Z Y q)
  have s4 := g.symmetric q (Z q) (leviCivitaFormula g X Y q)
  have s5 := g.symmetric q (X q) (leviCivitaFormula g Y Z q)
  have s6 := g.symmetric q (Y q) (leviCivitaFormula g X Z q)
  linarith

run_cmd Lean.logInfo "LC_KOSZUL:CONDITIONAL_ALGEBRA_NOT_PASS"

private theorem sum4_exchange_outer (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := by
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by
      apply Finset.sum_congr rfl; intro a ha
      exact Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := by
      apply Finset.sum_congr rfl; intro d hd
      exact Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
      apply Finset.sum_congr rfl; intro d hd
      apply Finset.sum_congr rfl; intro b hb
      exact Finset.sum_comm

private theorem sum4_exchange_inner (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
  apply Finset.sum_congr rfl; intro a ha
  calc
    _ = ∑ b, ∑ d, ∑ c, f a b c d := by
      apply Finset.sum_congr rfl; intro b hb
      exact Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl; intro d hd
      exact Finset.sum_comm

/-- Compatibility for the original chart formula and original metric. -/
theorem metric_compatible (g : SmoothMetric (n := n) M) (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    mvfderiv (𝓡 n) (fun p => g.tensor p (Y p) (Z p)) q (X q) =
      g.tensor q (leviCivitaFormula g Y X q) (Z q) +
      g.tensor q (Y q) (leviCivitaFormula g Z X q) := by
  let e := extChartAt (𝓡 n) q
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hlocal : chartPair g q Y Z =ᶠ[nhds (e q)]
      (fun z => g.tensor (e.symm z) (Y (e.symm z)) (Z (e.symm z))) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz] with z hz'
    exact chartPair_eq g q Y Z z hz'
  have hpair := chartPair_differentiableAt g q Y Z hY hZ
  have he : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n) e q :=
    (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model n) q)).mdifferentiableAt (by simp)
  have hcomp : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun p => chartPair g q Y Z (e p)) q :=
    (mdifferentiableAt_iff_differentiableAt.mpr hpair).comp q he
  have hlocalM : (fun p => chartPair g q Y Z (e p)) =ᶠ[nhds q]
      (fun p => g.tensor p (Y p) (Z p)) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds
      (mem_extChartAt_source q)] with p hp
    rw [chartPair_eq g q Y Z (e p) (e.map_source hp), e.left_inv hp]
  have hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun p => g.tensor p (Y p) (Z p)) q := hcomp.congr_of_eventuallyEq hlocalM.symm
  have hdir := chartScalar_directional q (fun p => g.tensor p (Y p) (Z p)) hf X
  have hfd := hlocal.fderiv_eq (𝕜 := ℝ)
  have hproduct := chartPair_fderiv g q Y Z hY hZ (chartVector q X (e q))
  have hgamma := christoffel_metric_compatible g q (e q) hz
  have hxframe : (∑ i : Fin n, (chartVector q X (e q)) i •
      EuclideanSpace.basisFun (Fin n) ℝ i) = chartVector q X (e q) := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (chartVector q X (e q))
  have hmetricdir (j k : Fin n) :
      fderiv ℝ (fun z => chartMetric g q z j k) (e q) (chartVector q X (e q)) =
      ∑ i : Fin n, (chartVector q X (e q)) i *
        ((∑ l : Fin n, christoffel g q (e q) l i j * chartMetric g q (e q) l k) +
         (∑ l : Fin n, christoffel g q (e q) l i k * chartMetric g q (e q) j l)) := by
    conv_lhs => rw [← hxframe]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hgamma i j k]
  have hYframe := chartFrame_reconstruct q Y (e q) hz
  have hZframe := chartFrame_reconstruct q Z (e q) hz
  rw [← hfd] at hdir
  have hscalar : mvfderiv (𝓡 n) (fun p => g.tensor p (Y p) (Z p)) q (X q) =
      (fderiv ℝ (chartPair g q Y Z) (e q)) (chartVector q X (e q)) := by
    convert! hdir.symm using 1
  rw [hproduct] at hscalar
  dsimp only [e] at hmetricdir hscalar
  simp_rw [hmetricdir] at hscalar
  let x := chartVector q X (e q)
  let y := chartVector q Y (e q)
  let z := chartVector q Z (e q)
  let dy := fderiv ℝ (chartVector q Y) (e q) x
  let dz := fderiv ℝ (chartVector q Z) (e q) x
  let G := chartMetric g q (e q)
  let gamma := christoffel g q (e q)
  let ay : Fin n → ℝ := fun l => dy l +
    ∑ i : Fin n, ∑ j : Fin n, gamma l i j * x i * y j
  let az : Fin n → ℝ := fun l => dz l +
    ∑ i : Fin n, ∑ k : Fin n, gamma l i k * x i * z k
  have hb1 : (∑ l : Fin n, ∑ k : Fin n, G l k * ay l * z k) =
      g.tensor q (leviCivitaFormula g Y X q) (Z q) := by
    have h := chartMetric_bilinear g q (e q) ay (fun k => z k)
    rw [hZframe] at h
    have heq : e.symm (e q) = q := extChartAt_to_inv q
    rw [heq] at h
    simpa only [G, ay, dy, gamma, x, y, z, leviCivitaFormula, e] using h
  have hb2 : (∑ j : Fin n, ∑ l : Fin n, G j l * y j * az l) =
      g.tensor q (Y q) (leviCivitaFormula g Z X q) := by
    have h := chartMetric_bilinear g q (e q) (fun j => y j) az
    rw [hYframe] at h
    have heq : e.symm (e q) = q := extChartAt_to_inv q
    rw [heq] at h
    simpa only [G, az, dz, gamma, x, y, z, leviCivitaFormula, e] using h
  have hA1 :
      (∑ j : Fin n, ∑ k : Fin n,
        (∑ i : Fin n, x i * (∑ l : Fin n, gamma l i j * G l k)) * y j * z k) =
      ∑ l : Fin n, ∑ k : Fin n,
        G l k * (∑ i : Fin n, ∑ j : Fin n, gamma l i j * x i * y j) * z k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n,
          G l k * gamma l i j * x i * y j * z k := by
        apply Finset.sum_congr rfl; intro j hj
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro l hl
        ring
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          G l k * gamma l i j * x i * y j * z k := sum4_exchange_outer _
      _ = _ := by
        apply Finset.sum_congr rfl; intro l hl
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        ring
  have hA2 :
      (∑ j : Fin n, ∑ k : Fin n,
        (∑ i : Fin n, x i * (∑ l : Fin n, gamma l i k * G j l)) * y j * z k) =
      ∑ j : Fin n, ∑ l : Fin n,
        G j l * y j * (∑ i : Fin n, ∑ k : Fin n, gamma l i k * x i * z k) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n,
          G j l * gamma l i k * x i * y j * z k := by
        apply Finset.sum_congr rfl; intro j hj
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro l hl
        ring
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n,
          G j l * gamma l i k * x i * y j * z k := sum4_exchange_inner _
      _ = _ := by
        apply Finset.sum_congr rfl; intro j hj
        apply Finset.sum_congr rfl; intro l hl
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro k hk
        ring
  rw [← hb1, ← hb2, hscalar]
  dsimp only [ay, az, dy, dz, G, gamma, x, y, z] at hA1 hA2 ⊢
  simp only [mul_add, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum] at hA1 hA2 ⊢
  ring_nf at hA1 hA2 ⊢
  linarith

run_cmd Lean.logInfo "LC_KOSZUL:METRIC_NOT_PASS"

/-- Torsion is the native manifold bracket at the point, with the selected chart. -/
theorem torsion_free (g : SmoothMetric (n := n) M) (q : M)
    (X Y : VectorField (n := n) (M := M))
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q) :
    leviCivitaFormula g Y X q - leviCivitaFormula g X Y q =
      _root_.VectorField.mlieBracket (𝓡 n) X Y q := by
  let e := extChartAt (𝓡 n) q
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hpX := native_pullback_eventuallyEq_chartVector q X
  have hpY := native_pullback_eventuallyEq_chartVector q Y
  have hdX := hpX.fderiv_eq (𝕜 := ℝ)
  have hdY := hpY.fderiv_eq (𝕜 := ℝ)
  have hx := hpX.self_of_nhds
  have hy := hpY.self_of_nhds
  have hsym := christoffel_lower_symmetric g q (e q)
  let bracket : VectorField (n := n) (M := M) :=
    _root_.VectorField.mlieBracket (𝓡 n) X Y
  have hbracket := chartFrame_reconstruct q bracket (e q) hz
  have hcoord : chartVector q bracket (e q) =
      fderiv ℝ (chartVector q Y) (e q) (chartVector q X (e q)) -
      fderiv ℝ (chartVector q X) (e q) (chartVector q Y (e q)) := by
    have hi := isInvertible_mfderiv_extChartAt (I := 𝓡 n) (mem_extChartAt_source q)
    conv_lhs => unfold chartVector
    dsimp only [e]
    rw [extChartAt_to_inv q]
    dsimp only [bracket, _root_.VectorField.mlieBracket]
    rw [_root_.VectorField.mlieBracketWithin_apply]
    simp only [ModelWithCorners.range_eq_univ, Set.preimage_univ, Set.univ_inter,
      _root_.VectorField.lieBracketWithin_univ, _root_.VectorField.lieBracket]
    simp only [ModelWithCorners.range_eq_univ] at hdX hdY hx hy
    rw [hi.self_apply_inverse, hdX, hdY, hx, hy]
    rfl
  rw [hcoord] at hbracket
  have hgamma (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q (e q) out i j *
        (chartVector q X (e q)) i * (chartVector q Y (e q)) j) =
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q (e q) out i j *
        (chartVector q Y (e q)) i * (chartVector q X (e q)) j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym out j i]
    ring
  dsimp only [e] at hbracket
  rw [extChartAt_to_inv q] at hbracket
  dsimp only [bracket] at hbracket
  unfold leviCivitaFormula
  rw [← hbracket]
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  apply Finset.sum_congr rfl
  intro out hout
  rw [hgamma out]
  congr 1
  simp only [PiLp.sub_apply]
  ring

run_cmd Lean.logInfo "LC_KOSZUL:TORSION_NOT_PASS"

/-- Koszul formula for the original metric and native manifold bracket. -/
theorem koszul (g : SmoothMetric (n := n) M) (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    g.tensor q (leviCivitaFormula g Y X q) (Z q) =
      (mvfderiv (𝓡 n) (fun p => g.tensor p (Y p) (Z p)) q (X q) +
       mvfderiv (𝓡 n) (fun p => g.tensor p (Z p) (X p)) q (Y q) -
       mvfderiv (𝓡 n) (fun p => g.tensor p (X p) (Y p)) q (Z q) -
       g.tensor q (Y q) (_root_.VectorField.mlieBracket (𝓡 n) X Z q) -
       g.tensor q (Z q) (_root_.VectorField.mlieBracket (𝓡 n) Y X q) +
       g.tensor q (X q) (_root_.VectorField.mlieBracket (𝓡 n) Z Y q)) / 2 := by
  apply koszul_of_compatibility_and_torsion g q X Y Z
  · exact metric_compatible g q X Y Z hX hY hZ
  · exact metric_compatible g q Y Z X hY hZ hX
  · exact metric_compatible g q Z X Y hZ hX hY
  · exact torsion_free g q X Z hX hZ
  · exact torsion_free g q Y X hY hX
  · exact torsion_free g q Z Y hZ hY

run_cmd Lean.logInfo "LC_KOSZUL:KOSZUL_NOT_PASS"
run_cmd Lean.logInfo "LC_KOSZUL:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
