import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.FullContracts20261013.ASDAdjoint
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open ASDAdjoint (OffAxisSource coverPoint coverTangent)
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

section Chart

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  {ν : ℕ}

private theorem actual_normal_projection_coordinates (z : Model 4) :
    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]

private theorem actual_normal_cover_coordinates (n : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) =
      NormalCone.coverMap n (ASDGeometry.normalProjection z) := by
  let a := NormalCone.coverMap n (ASDGeometry.normalProjection z)
  change ASDGeometry.normalProjection
        (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion a) = a
  rw [actual_normal_projection_coordinates]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

private theorem actual_off_axis_source_iff (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4) :
    z ∈ ASDAdjoint.OffAxisSource (G := G) ν C ↔
      z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0 := by
  constructor
  · rintro ⟨hz, hno⟩
    refine ⟨hz, ?_⟩
    intro h
    apply hno
    apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).2
    have hzero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
      norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
    unfold ASDGeometry.normalUniformizingCoordinates
    rw [h, hzero, map_zero, add_zero]
    constructor <;> simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left]
  · rintro ⟨hz,hN⟩
    refine ⟨hz,?_⟩
    intro h
    have hZ := (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).1 h
    apply NormalCone.coverMap_ne_zero ν hN
    rw [← actual_normal_cover_coordinates, actual_normal_projection_coordinates]
    ext i
    fin_cases i <;> simp [hZ.1,hZ.2]

private theorem actual_off_axis_source_dense_in_uniformizing_source
    (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingSource G ν C ⊆ closure (ASDAdjoint.OffAxisSource (G := G) ν C) := by
  let N := ASDGeometry.normalProjection.toLinearMap.ker
  have hN : N ≠ ⊤ := by
    intro h
    have hL : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ N := by
      rw [h]
      exact Submodule.mem_top
    have h := LinearMap.mem_ker.mp hL
    change ASDGeometry.normalProjection (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 at h
    rw [actual_normal_projection_coordinates] at h
    have h₀ := congrFun (congrArg WithLp.ofLp h) (0 : Fin 2)
    simp at h₀
  have hDense : Dense (N : Set (Model 4))ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    exact hN (N.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr hn))
  have hEq : ASDAdjoint.OffAxisSource (G := G) ν C =
      ASDGeometry.uniformizingSource G ν C ∩ (N : Set (Model 4))ᶜ := by
    ext z
    rw [actual_off_axis_source_iff]
    rfl
  intro z hz
  rw [hEq]
  exact hDense.open_subset_closure_inter (ASDGeometry.uniformizingSource_isOpen G ν C) hz

private theorem punctured_open (C : AdaptedNormalChart G) :
    IsOpen (OffAxisSource (G := G) ν C) := by
  have heq : OffAxisSource (G := G) ν C =
      uniformizingSource G ν C ∩ {w | normalProjection w ≠ 0} := by
    ext w
    exact actual_off_axis_source_iff C w
  rw [heq]
  exact (uniformizingSource_isOpen G ν C).inter
    (isOpen_ne_fun normalProjection.continuous continuous_const)

private theorem punctured_smooth (C : AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (uniformizingMap G ν C)
      (OffAxisSource (G := G) ν C) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro w hw
  obtain ⟨hs, hn⟩ := (actual_off_axis_source_iff C w).mp hw
  exact (uniformizingMap_contMDiffAt G ν C hs hn).contMDiffWithinAt

end Chart

-- A constant vector on the cover model is inserted in the correct
-- tangent fiber before composing with the tangent map of the uniformizer.
private theorem constant_vector
    (v : Model 4) (x : Model 4) :
    ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4).tangent ∞
      (fun y : Model 4 =>
        (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
          TangentBundle 𝓘(ℝ, Model 4) (Model 4))) x := by
  let V : ∀ y : Model 4, TangentSpace 𝓘(ℝ, Model 4) y :=
    fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v
  apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := V)).mpr
  exact contDiffAt_const

-- Work on the original open domain throughout. In particular a single
-- C-infinity germ is never enlarged to a C-infinity neighborhood.
private theorem smooth_direction
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 4) S] [IsManifold (𝓡 4) ∞ S]
    (b : ∀ s : S, TangentSpace (𝓡 4) s →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) S => b t.proj t.2))
    (ι : Model 4 → S) (U : Set (Model 4)) (hU : IsOpen U)
    (hι : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ ι U)
    (x : Model 4) (hx : x ∈ U) (v : Model 4) :
    ContDiffAt ℝ ∞ (fun y => b (ι y) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ι y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))) x := by
  have ht := hι.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have he := hb.comp_contMDiffOn ht
  let V : Model 4 → TangentBundle 𝓘(ℝ, Model 4) (Model 4) :=
    fun y => ⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩
  have hv : ContMDiffWithinAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4).tangent ∞ V U x :=
    (constant_vector v x).contMDiffWithinAt
  have hcomp := (he (V x) hx).comp x hv (fun _ hy => hy)
  apply ((hcomp.contMDiffAt (hU.mem_nhds hx)).contDiffAt).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  change b (ι y) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ι y (V y).2) =
    b (ι y) (mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) ι U y (V y).2)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hy)]

-- The finite-dimensional evaluation criterion reconstructs a continuous
-- linear map from its evaluations on a finite basis of the domain.
private theorem smooth_covector
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 4) S] [IsManifold (𝓡 4) ∞ S]
    (b : ∀ s : S, TangentSpace (𝓡 4) s →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) S => b t.proj t.2))
    (ι : Model 4 → S) (U : Set (Model 4)) (hU : IsOpen U)
    (hι : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ ι U)
    (x : Model 4) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => (b (ι y)).comp
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ι y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))) x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  exact (smooth_direction b hb ι U hU hι x hx v).contDiffWithinAt

-- Evaluation on a variable vector will also be used for the corrected
-- covector. The preimage condition only concerns the base coordinate.
private theorem smooth_evaluation
    (U : Set (Model 4)) (f : Model 4 → Model 4 →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => f p.1 p.2)
      (Prod.fst ⁻¹' U) := by
  have hp : ContDiffOn ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4)
      (Prod.fst ⁻¹' U) := contDiff_fst.contDiffOn
  have hq : ContDiffOn ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4)
      (Prod.fst ⁻¹' U) := contDiff_snd.contDiffOn
  exact (hf.comp hp (fun _ hx => hx)).clm_apply hq

private theorem uniqueness_on_source
    (U T : Set (Model 4)) (hU : IsOpen U) (hsub : T ⊆ U)
    (hd : U ⊆ closure T)
    (f g : Model 4 → Model 4 →L[ℝ] ℝ)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z : T, ∀ v, f z.val v = g z.val v) :
    EqOn f g U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] g ∧
      ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n g w := by
  have ht : EqOn f g T := by
    intro z hz
    exact ContinuousLinearMap.ext (he ⟨z, hz⟩)
  have hu := ht.of_subset_closure hf hg hsub hd
  refine ⟨hu, ?_⟩
  intro w hw
  have heq : f =ᶠ[𝓝 w] g := by
    filter_upwards [hU.mem_nhds hw] with x hx
    exact hu hx
  exact ⟨heq, fun n => (heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩

-- Differentiate the actual open inclusion. Its inverse is the one used
-- in the definition of coverTangent, so no change of trivialization
-- intervenes when the ambient covector is evaluated.
private theorem inverse_cancels
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (q : Complement G) :
    letI := G.ambientCharts
    ∀ u : TangentSpace (𝓡 4) q.val,
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Completion.Ambient d) q
        (inclusionDerivativeInverse G q u) = u := by
  let _ := G.ambientCharts
  intro u
  rw [original_complement_inclusion_derivative_is_identity G q]
  exact original_complement_inclusion_inverse_is_identity G q u

private theorem restricted_smooth
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let c := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Complement G) => c t.proj t.2) := by
  intro b hb j c
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hj : ContMDiff (𝓡 4) (𝓡 4) ∞ j :=
    contMDiff_subtype_val (U := G.complementOpen)
  exact hb.comp (hj.contMDiff_tangentMap (m := ∞) (by simp))

/-- The smooth pullback on the punctured chart is the evaluation of the
actual complement form on the actual cover tangent. Its values determine
every continuous extension on the full open chart, including its germs. -/
theorem theAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ν : ℕ), 0 < ν → ∀ (C : AdaptedNormalChart G)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let U := uniformizingSource G ν C
    let T := OffAxisSource (G := G) ν C
    let D := uniformizingMap G ν C
    let H := fun w : Model 4 => (b (D w)).comp
      ((uniformizingDerivative G ν C w).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let c := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    IsOpen U ∧ IsOpen T ∧ U ⊆ closure T ∧
    (∀ w, w ∈ T ↔ w ∈ U ∧ normalProjection w ≠ 0) ∧
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ D T ∧
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Complement G) => c t.proj t.2) ∧
    ContDiffOn ℝ ∞ H T ∧
    ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => H p.1 p.2)
      (Prod.fst ⁻¹' T) ∧
    (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V T →
      ContDiffOn ℝ ∞ (fun w => b (D w) (uniformizingDerivative G ν C w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (V w)))) T) ∧
    (∀ w v, H w v = b (D w) (uniformizingDerivative G ν C w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) ∧
    (∀ q : Complement G, ∀ u : TangentSpace (𝓡 4) q.val,
      mfderiv (𝓡 4) (𝓡 4) j q (inclusionDerivativeInverse G q u) = u ∧
      c q (inclusionDerivativeInverse G q u) = b q.val u) ∧
    (∀ z : T, j (coverPoint ν C z) = D z.val ∧
      (∀ v, mfderiv (𝓡 4) (𝓡 4) j (coverPoint ν C z) (coverTangent ν C z v) =
        uniformizingDerivative G ν C z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) ∧
      H z.val = (c (coverPoint ν C z)).comp (coverTangent ν C z) ∧
      ∀ v, H z.val v = c (coverPoint ν C z) (coverTangent ν C z v)) ∧
    ∀ f g : Model 4 → Model 4 →L[ℝ] ℝ,
      ContinuousOn f U → ContinuousOn g U →
      (∀ z : T, ∀ v, f z.val v = g z.val v) →
      EqOn f g U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] g ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n g w := by
  intro K d G ν _hν C b hb U T D H j c
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hU : IsOpen U := uniformizingSource_isOpen G ν C
  have hT : IsOpen T := punctured_open C
  have hd : U ⊆ closure T := actual_off_axis_source_dense_in_uniformizing_source C
  have hsub : T ⊆ U := by
    intro w hw
    exact hw.1
  have hD : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ D T := punctured_smooth C
  have hH : ContDiffOn ℝ ∞ H T := by
    intro w hw
    exact (smooth_covector b hb D T hT hD w hw).contDiffWithinAt
  refine ⟨hU, hT, hd, actual_off_axis_source_iff C, hD, restricted_smooth G b hb,
    hH, smooth_evaluation T H hH, ?_, fun _ _ => rfl, ?_, ?_,
    uniqueness_on_source U T hU hsub hd⟩
  · intro V hV
    exact hH.clm_apply hV
  · intro q u
    have he := inverse_cancels G q u
    exact ⟨he, congrArg (b q.val) he⟩
  intro z
  let q := coverPoint ν C z
  let L := (uniformizingDerivative G ν C z.val).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm.toContinuousLinearMap
  have hL (v : Model 4) :
      mfderiv (𝓡 4) (𝓡 4) j q (coverTangent ν C z v) = L v :=
    inverse_cancels G q (L v)
  have he (v : Model 4) : H z.val v = c q (coverTangent ν C z v) :=
    congrArg (b q.val) (hL v).symm
  refine ⟨rfl, hL, ?_, he⟩
  apply ContinuousLinearMap.ext
  exact he

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (ν : ℕ), 0 < ν → ∀ (C : AdaptedNormalChart G)
      (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let U := uniformizingSource G ν C
    let T := OffAxisSource (G := G) ν C
    let D := uniformizingMap G ν C
    let H := fun w : Model 4 => (b (D w)).comp
      ((uniformizingDerivative G ν C w).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let c := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    IsOpen U ∧ IsOpen T ∧ U ⊆ closure T ∧
    (∀ w, w ∈ T ↔ w ∈ U ∧ normalProjection w ≠ 0) ∧
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ D T ∧
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Complement G) => c t.proj t.2) ∧
    ContDiffOn ℝ ∞ H T ∧
    ContDiffOn ℝ ∞ (fun p : Model 4 × Model 4 => H p.1 p.2)
      (Prod.fst ⁻¹' T) ∧
    (∀ V : Model 4 → Model 4, ContDiffOn ℝ ∞ V T →
      ContDiffOn ℝ ∞ (fun w => b (D w) (uniformizingDerivative G ν C w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (V w)))) T) ∧
    (∀ w v, H w v = b (D w) (uniformizingDerivative G ν C w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) ∧
    (∀ q : Complement G, ∀ u : TangentSpace (𝓡 4) q.val,
      mfderiv (𝓡 4) (𝓡 4) j q (inclusionDerivativeInverse G q u) = u ∧
      c q (inclusionDerivativeInverse G q u) = b q.val u) ∧
    (∀ z : T, j (coverPoint ν C z) = D z.val ∧
      (∀ v, mfderiv (𝓡 4) (𝓡 4) j (coverPoint ν C z) (coverTangent ν C z v) =
        uniformizingDerivative G ν C z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) ∧
      H z.val = (c (coverPoint ν C z)).comp (coverTangent ν C z) ∧
      ∀ v, H z.val v = c (coverPoint ν C z) (coverTangent ν C z v)) ∧
    ∀ f g : Model 4 → Model 4 →L[ℝ] ℝ,
      ContinuousOn f U → ContinuousOn g U →
      (∀ z : T, ∀ v, f z.val v = g z.val v) →
      EqOn f g U ∧ ∀ w ∈ U, f =ᶠ[𝓝 w] g ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n g w := theAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

end KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover
