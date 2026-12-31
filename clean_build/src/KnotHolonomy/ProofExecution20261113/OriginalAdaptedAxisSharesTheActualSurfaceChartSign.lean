import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionOrientedNormalFrame ASDGeometry ASDNormalConventions

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisSharesTheActualSurfaceChartSign

-- Both normal and surface charts are parametrizations by open subsets of
-- model spaces. Their orientation coefficients are computed in exactly
-- the same way, without selecting a positive frame on either source.
private theorem chartBasisNonzero
    {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Model n) P]
    (O : SmoothOrientation (n := n) P)
    (D : OpenPartialHomeomorph (Model n) P)
    (hD : ContMDiffOn 𝓘(ℝ, Model n) (𝓡 n) ∞ D D.source)
    (hInv : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞ D.symm D.target)
    (x : Model n) (hx : x ∈ D.source) :
    O.topForm (D x) (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) D x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) ≠ 0 := by
  let I := 𝓘(ℝ, Model n)
  have hd : D.MDifferentiable I (𝓡 n) :=
    ⟨hD.mdifferentiableOn (by simp), hInv.mdifferentiableOn (by simp)⟩
  have hi : Injective (mfderiv I (𝓡 n) D x) := hd.mfderiv_injective hx
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  let v := fun i : Fin n => mfderiv I (𝓡 n) D x (b i)
  have hv : LinearIndependent ℝ v := b.linearIndependent.map'
    (mfderiv I (𝓡 n) D x).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hdim : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) (D x)) := by
    change Fintype.card (Fin n) = Module.finrank ℝ (Model n)
    simp [Model]
  let B := basisOfLinearIndependentOfCardEqFinrank' v hv hdim
  have hB : (B : Fin n → TangentSpace (𝓡 n) (D x)) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv hdim
  let f := O.topForm (D x)
  have hf : f.toAlternatingMap ≠ 0 := by
    intro hz
    apply O.nonvanishing (D x)
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simpa using hz
  have hb : f B ≠ 0 := (AlternatingMap.map_basis_ne_zero_iff B f.toAlternatingMap).2 hf
  rw [hB] at hb
  exact hb

-- Flipping just the first surface vector is enough for the negative
-- case. In particular the ordered pair of normal vectors stays fixed.
private theorem flipFirst
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin n → V) (i : Fin n) :
    f (Function.update v i (-v i)) = -f v := by
  rw [f.map_update_neg, Function.update_eq_self]

private theorem flipInFourSlots
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W)
    (v : Fin 2 → V) (r s : W) :
    let u := Function.update v 0 (-v 0)
    g ![L (u 0), L (u 1), r, s] = -g ![L (v 0), L (v 1), r, s] := by
  let w : Fin 4 → W := ![L (v 0), L (v 1), r, s]
  let u := Function.update v 0 (-v 0)
  have h0 : u 0 = -v 0 := Function.update_self _ _ _
  have h1 : u 1 = v 1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
  have he : (![L (u 0), L (u 1), r, s] : Fin 4 → W) =
      Function.update w 0 (-w 0) := by
    rw [h0, h1, map_neg]
    funext i
    fin_cases i <;> simp [w, Function.update]
  change g ![L (u 0), L (u 1), r, s] = -g w
  rw [he]
  exact flipFirst g w 0

private theorem signedExtension
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (g : W [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (L : V →ₗ[ℝ] W) (r s : W)
    (h : ∀ v : Fin 2 → V, 0 < f v → 0 < g ![L (v 0), L (v 1), r, s])
    (v : Fin 2 → V) (hv : f v ≠ 0) :
    0 < g ![L (v 0), L (v 1), r, s] * f v := by
  rcases lt_or_gt_of_ne hv with hn | hp
  · let u := Function.update v 0 (-v 0)
    have hu : 0 < f u := by
      rw [show f u = -f v from flipFirst f v 0]
      exact neg_pos.mpr hn
    have hgu := h u hu
    have he : g ![L (u 0), L (u 1), r, s] =
        -g ![L (v 0), L (v 1), r, s] := flipInFourSlots g L v r s
    rw [he] at hgu
    exact mul_pos_of_neg_of_neg (neg_pos.mp hgu) hn
  · exact mul_pos (h v hp) hp

private theorem signsOfProduct (a b : ℝ) (h : 0 < a * b) :
    (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0) := by
  rcases (mul_pos_iff.mp h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨iff_of_true ha hb, iff_of_false ha.not_gt hb.not_gt⟩
  · exact ⟨iff_of_false ha.not_gt hb.not_gt, iff_of_true ha hb⟩

-- The derivative of the axis map is the literal inclusion in slots 0,1.
private def axisLinear : Model 2 →L[ℝ] Model 4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)

private theorem axisValue (x : Model 2) :
    axisLinear x = axisCoordinates x := rfl

private theorem axisSource (x : Model 2) (U : Set (Model 2))
    (hx : x ∈ U) (a : ℝ) (ha : 0 < a) :
    axisCoordinates x ∈ {w | baseCoordinates w ∈ U ∧ normalRadius w < a} := by
  have hb : baseCoordinates (axisCoordinates x) = x := by
    ext i
    fin_cases i <;> simp [axisCoordinates, baseCoordinates, EuclideanSpace.basisFun_apply]
  have hr : normalRadius (axisCoordinates x) = 0 := by
    simp [normalRadius, axisCoordinates, EuclideanSpace.basisFun_apply]
  exact ⟨hb.symm ▸ hx, by rw [hr]; exact ha⟩

private theorem orderedAxis :
    axisLinear (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      EuclideanSpace.basisFun (Fin 4) ℝ 0 ∧
    axisLinear (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      EuclideanSpace.basisFun (Fin 4) ℝ 1 := by
  simp [axisValue, axisCoordinates, EuclideanSpace.basisFun_apply]

-- Use an equality of germs, since the identification of the base chart
-- with the zero section is given only over U.
private theorem horizontalDerivative
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [ChartedSpace (Model 2) P] [ChartedSpace (Model 4) Q]
    (D : Model 4 → Q) (χ : Model 2 → P) (F : P → Q)
    (x : Model 2)
    (hD : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ D (axisCoordinates x))
    (hχ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ x)
    (hF : ContMDiffAt (𝓡 2) (𝓡 4) ∞ F (χ x))
    (he : ∀ᶠ y in 𝓝 x, D (axisCoordinates y) = F (χ y))
    (v : Model 2) :
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) D (axisCoordinates x) (axisLinear v) =
      mfderiv (𝓡 2) (𝓡 4) F (χ x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x v) := by
  let I := 𝓘(ℝ, Model 2)
  let J := 𝓘(ℝ, Model 4)
  have eg : D ∘ axisLinear =ᶠ[𝓝 x] F ∘ χ := he
  have h₁ : MDifferentiableAt J (𝓡 4) D (axisLinear x) :=
    hD.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt I (𝓡 2) χ x := hχ.mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt (𝓡 2) (𝓡 4) F (χ x) := hF.mdifferentiableAt (by simp)
  have hd := eg.mfderiv_eq (I := I) (I' := 𝓡 4)
  rw [mfderiv_comp x h₁ axisLinear.mdifferentiableAt,
    mfderiv_comp x h₃ h₂, axisLinear.mfderiv_eq] at hd
  exact DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)

-- The two ordered normal slots use the inverse of the actual chart.
-- This identity also works at surface points covered by another base
-- parametrization, since it uses only the chart value and its source.
private theorem normalSlot :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (C : AdaptedNormalChart G) (z : Model 4) (p : Completion.Surface d),
    z ∈ C.chart.source → C.chart z = Completion.surfaceMap d p →
    ∀ i : Fin 2, chartNormalFrame G C p i =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  dsimp only
  intro C z p hz hpoint i
  have hinv : C.chart.symm (Completion.surfaceMap d p) = z := by
    rw [← hpoint, C.chart.left_inv hz]
  unfold chartNormalFrame
  rw [hinv]

-- Match all four slots before applying either orientation. The inverse
-- inside chartNormalFrame is evaluated at the embedded surface point.
private theorem orderedAxisCoefficient :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d) (x : Model 2),
    let χ := surfaceChart d t
    x ∈ χ.source →
    axisCoordinates x ∈ C.chart.source →
    (∀ᶠ y in 𝓝 x, C.chart (axisCoordinates y) = Completion.surfaceMap d (χ y)) →
    let p := χ x
    let D := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (axisCoordinates x)
    let v := fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    let L := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
    G.ambientOrientation.topForm (C.chart (axisCoordinates x))
      (fun i => D (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
    G.ambientOrientation.topForm (Completion.surfaceMap d p)
      ![L (v 0), L (v 1), chartNormalFrame G C p 0, chartNormalFrame G C p 1] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro C t x hx hz he
  let χ := surfaceChart d t
  let p := χ x
  let z := axisCoordinates x
  let D := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
  let v := fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let L := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let w : Fin 4 → Model 4 := fun i => D (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hpoint : C.chart z = Completion.surfaceMap d p := he.self_of_nhds
  have hχ := (surfaceChart_spec d t).2.2.1.contMDiffAt (χ.open_source.mem_nhds hx)
  have hD := C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)
  have h := horizontalDerivative C.chart χ (Completion.surfaceMap d) x hD hχ
    (G.surfaceEmbedding.contMDiff p) he
  have h0 : w 0 = L (v 0) := by
    have e := h (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    rw [orderedAxis.1] at e
    exact e
  have h1 : w 1 = L (v 1) := by
    have e := h (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    rw [orderedAxis.2] at e
    exact e
  have h2 : w 2 = chartNormalFrame G C p 0 :=
    (normalSlot d C z p hz hpoint 0).symm
  have h3 : w 3 = chartNormalFrame G C p 1 :=
    (normalSlot d C z p hz hpoint 1).symm
  have hw : w = ![L (v 0), L (v 1), chartNormalFrame G C p 0,
      chartNormalFrame G C p 1] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  calc
    _ = G.ambientOrientation.topForm (Completion.surfaceMap d p) w :=
      congrArg (fun y => G.ambientOrientation.topForm y w) hpoint
    _ = _ := congrArg (fun b : Fin 4 → Model 4 =>
      G.ambientOrientation.topForm (Completion.surfaceMap d p) b) hw

/-- The adapted chart and surface parametrization have the same sign on
the axis. Both coefficients are nonzero, including for a negative chart. -/
theorem adapted_axis_shares_the_actual_surface_chart_sign :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
    (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let S := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (∀ w ∈ C.chart.source, A w ≠ 0) ∧
    ∀ x ∈ U, axisCoordinates x ∈ C.chart.source ∧
      S x ≠ 0 ∧ 0 < A (axisCoordinates x) * S x ∧
      (0 < A (axisCoordinates x) ↔ 0 < S x) ∧
      (A (axisCoordinates x) < 0 ↔ S x < 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro C t U a hpos ho hU ha hsrc haxis
  let χ := surfaceChart d t
  have hχ := (surfaceChart_spec d t).2.2
  constructor
  · exact chartBasisNonzero G.ambientOrientation C.chart C.smooth C.smooth_inverse
  intro x hx
  let p := χ x
  let z := axisCoordinates x
  have hz : z ∈ C.chart.source := by
    rw [hsrc]
    exact axisSource x U hx a ha
  have hp : Completion.surfaceMap d p ∈ C.chart.target := by
    have h := C.chart.map_source hz
    rw [show C.chart z = Completion.surfaceMap d p from haxis x hx] at h
    exact h
  have he : ∀ᶠ y in 𝓝 x, C.chart (axisCoordinates y) = Completion.surfaceMap d (χ y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact haxis y hy
  let v := fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let L := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let f := G.surfaceOrientation.topForm p
  let g := G.ambientOrientation.topForm (Completion.surfaceMap d p)
  have hv : f v ≠ 0 :=
    chartBasisNonzero G.surfaceOrientation χ hχ.1 hχ.2 x (hU hx)
  have hmul := signedExtension f.toAlternatingMap g.toAlternatingMap L.toLinearMap
    (chartNormalFrame G C p 0) (chartNormalFrame G C p 1) (hpos p hp) v hv
  refine ⟨hz, hv, ?_⟩
  rw [orderedAxisCoefficient d C t x (hU hx) hz he]
  exact ⟨hmul, signsOfProduct _ _ hmul⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
    (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let S := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (∀ w ∈ C.chart.source, A w ≠ 0) ∧
    ∀ x ∈ U, axisCoordinates x ∈ C.chart.source ∧
      S x ≠ 0 ∧ 0 < A (axisCoordinates x) * S x ∧
      (0 < A (axisCoordinates x) ↔ 0 < S x) ∧
      (A (axisCoordinates x) < 0 ↔ S x < 0) := adapted_axis_shares_the_actual_surface_chart_sign

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisSharesTheActualSurfaceChartSign
