import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface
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
open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis

-- The map used for the smooth extension is the original linear projection
-- onto the first two coordinates, including its action on tangent vectors.
private def firstPair : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem base_unchanged (ν : ℕ) (w : Model 4) :
    baseCoordinates (normalUniformizingCoordinates ν w) = baseCoordinates w := by
  have h₀ : normalUniformizingCoordinates ν w 0 = w 0 := by
    simp [normalUniformizingCoordinates, tangentialProjection, normalInclusion,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have h₁ : normalUniformizingCoordinates ν w 1 = w 1 := by
    simp [normalUniformizingCoordinates, tangentialProjection, normalInclusion,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp only [baseCoordinates, h₀, h₁]

private theorem axis_fixed (ν : ℕ) (z : Model 4) (hz : normalProjection z = 0) :
    (z 2 = 0 ∧ z 3 = 0) ∧ normalUniformizingCoordinates ν z = z := by
  have hp : normalProjection z 0 = z 2 ∧ normalProjection z 1 = z 3 := by
    simp [normalProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hz] at hp
  have h₂ : z 2 = 0 := hp.1.symm
  have h₃ : z 3 = 0 := hp.2.symm
  have h0 : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  refine ⟨⟨h₂, h₃⟩, ?_⟩
  rw [normalUniformizingCoordinates, hz, h0, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [tangentialProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, h₂, h₃]

-- A constant vector on the base plane is inserted in the correct
-- tangent fiber before composing with the tangent map of L.
private theorem constant_vector
    (v : Model 2) (x : Model 2) :
    ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2).tangent ∞
      (fun y : Model 2 =>
        (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩ :
          TangentBundle 𝓘(ℝ, Model 2) (Model 2))) x := by
  let V : ∀ y : Model 2, TangentSpace 𝓘(ℝ, Model 2) y :=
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
    (ι : Model 2 → S) (U : Set (Model 2)) (hU : IsOpen U)
    (hι : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ ι U)
    (x : Model 2) (hx : x ∈ U) (v : Model 2) :
    ContDiffAt ℝ ∞ (fun y => b (ι y) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) ι y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))) x := by
  have ht := hι.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have he := hb.comp_contMDiffOn ht
  let V : Model 2 → TangentBundle 𝓘(ℝ, Model 2) (Model 2) :=
    fun y => ⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v⟩
  have hv : ContMDiffWithinAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2).tangent ∞ V U x :=
    (constant_vector v x).contMDiffWithinAt
  have hcomp := (he (V x) hx).comp x hv (fun _ hy => hy)
  apply ((hcomp.contMDiffAt (hU.mem_nhds hx)).contDiffAt).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  change b (ι y) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) ι y (V y).2) =
    b (ι y) (mfderivWithin 𝓘(ℝ, Model 2) (𝓡 4) ι U y (V y).2)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hy)]

-- The finite-dimensional evaluation criterion reconstructs a continuous
-- linear map from its evaluations on a finite basis of the domain.
private theorem smooth_covector
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 4) S] [IsManifold (𝓡 4) ∞ S]
    (b : ∀ s : S, TangentSpace (𝓡 4) s →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) S => b t.proj t.2))
    (ι : Model 2 → S) (U : Set (Model 2)) (hU : IsOpen U)
    (hι : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ ι U)
    (x : Model 2) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => (b (ι y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) ι y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))) x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro v
  exact (smooth_direction b hb ι U hU hι x hx v).contDiffWithinAt

-- Germ equality identifies the two target fibers. This step precedes
-- all applications of the ordinary chain rule to the chart map.
private theorem evaluation_of_germ
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    {f g : Model 4 → M} {w : Model 4} (he : f =ᶠ[𝓝 w] g)
    (v : TangentSpace 𝓘(ℝ, Model 4) w) :
    b (f w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) f w v) =
      b (g w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) g w v) := by
  rw [he.mfderiv_eq, he.self_of_nhds]
  rfl

private theorem base_derivative (w u : Model 4) :
    mvfderiv 𝓘(ℝ, Model 4) baseCoordinates w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) = baseCoordinates u := by
  change mvfderiv 𝓘(ℝ, Model 4) firstPair w
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) = firstPair u
  rw [mvfderiv_eq_fderiv, firstPair.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg firstPair ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).apply_symm_apply u)

-- This is the only place we need a derivative of the map into the
-- ambient manifold from the covering chart. The application below
-- supplies it strictly away from the axis.
private theorem off_axis_evaluation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (b A : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (P : M → M) (D : Model 4 → M) (L : Model 2 → M)
    (w : Model 4)
    (hA : A (D w) = (b (P (D w))).comp (mfderiv (𝓡 4) (𝓡 4) P (D w)))
    (hP : MDifferentiableAt (𝓡 4) (𝓡 4) P (D w))
    (hD : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) D w)
    (hL : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 4) L (baseCoordinates w))
    (he : P ∘ D =ᶠ[𝓝 w] (L ∘ baseCoordinates)) (u : Model 4) :
    let a := fun y : Model 2 => (b (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    A (D w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) D w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) =
        a (baseCoordinates w) (baseCoordinates u) := by
  intro a
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u
  have hbase : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) baseCoordinates w :=
    (show ContDiff ℝ ∞ baseCoordinates from firstPair.contDiff).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  calc
    _ = b ((P ∘ D) w) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (P ∘ D) w v) := by
      rw [hA, mfderiv_comp w hP hD]
      rfl
    _ = b ((L ∘ baseCoordinates) w)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (L ∘ baseCoordinates) w v) :=
      evaluation_of_germ b he v
    _ = a (baseCoordinates w) (mvfderiv 𝓘(ℝ, Model 4) baseCoordinates w v) := by
      rw [mfderiv_comp w hL hbase]
      rfl
    _ = _ := congrArg (a (baseCoordinates w)) (base_derivative w u)

-- This coefficient is defined on the full inverse image of U under
-- the base projection. Neither its definition nor its smoothness uses
-- regularity of the angular map.
private theorem smooth_extension
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (U : Set (Model 2))
    (ha : ∀ x ∈ U, ContDiffAt ℝ ∞ a x) :
    ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
      (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
      (∀ w v, B w (normalInclusion v) = 0) ∧
      ∀ ν w, B (normalUniformizingCoordinates ν w) = B w := by
  let B := fun w : Model 4 => (a (baseCoordinates w)).comp firstPair
  refine ⟨B, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro w hw
    have hc : ContDiffAt ℝ ∞ baseCoordinates w := firstPair.contDiff.contDiffAt
    have hconst : ContDiffAt ℝ ∞ (fun _ : Model 4 => firstPair) w := contDiffAt_const
    exact (((ha _ hw).comp w hc).clm_comp hconst).contDiffWithinAt
  · intro w v
    have hzero : firstPair (normalInclusion v) = 0 := by
      change baseCoordinates (normalInclusion v) = 0
      simp [baseCoordinates, normalInclusion, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
    change a (baseCoordinates w) (firstPair (normalInclusion v)) = 0
    rw [hzero, map_zero]
  · intro ν w
    unfold B
    rw [base_unchanged]

/-- One ambient form keeps the prescribed spatial readings at both ends.
Whenever the projection has a local base factorization, the same form
has a smooth extension of its actual off-axis pullback. -/
theorem theSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (O : Set (Completion.Ambient d)), IsOpen O →
    range (Completion.surfaceMap d) ⊆ O →
    ∀ P : Completion.Ambient d → Completion.Ambient d,
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∀ F : Bool → ∀ x : UnitS3, TangentSpace (𝓡 3) x →L[ℝ] ℝ,
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      openEndMap (d := d) e p ∈ O →
      b (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) →
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        A (openEndMap (d := d) e p) = b (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          A (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              F e p.1 v.1) ∧
      ∀ (L : Model 2 → Completion.Ambient d) (U : Set (Model 2)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L U →
        let a := fun y : Model 2 => (b (L y)).comp
          ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
        ContDiffOn ℝ ∞ a U ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
          (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
          (∀ w v, B w (normalInclusion v) = 0) ∧
          (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
          ∀ (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4),
            z ∈ uniformizingSource G ν C → normalProjection z = 0 →
            baseCoordinates z ∈ U →
            (∀ᶠ w in 𝓝 z, P (C.chart w) = L (baseCoordinates w)) →
            let D := uniformizingMap G ν C
            ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
              w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
              P (D w) = L (baseCoordinates w) ∧
              ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
              ContDiffAt ℝ ∞ B w ∧
              (normalProjection w ≠ 0 → ∀ u : Model 4,
                A (D w) (uniformizingDerivative G ν C w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := by
  intro K d G O hO hs P hP b hb R F hcompat hend
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let Y := {y : Completion.Ambient d | ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
    1 < p.2.val ∧ openEndMap (d := d) e p = y}
  have hY : ∀ y ∈ Y ∩ O, b y = R y := by
    rintro _ ⟨⟨e, p, hp, rfl⟩, ho⟩
    exact hcompat e p hp ho
  obtain ⟨χ, A, V, hχ, hi, hsup, hop, hsub, hcl, hformula, hA, hfar,
      hnear, hplateau, hfix, _hjets, _hwindow⟩ :=
    oneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface G O hO hs P hP b hb Y hY
  refine ⟨χ, A, V, hχ, hi, hsup, hop, hsub, hcl, hformula, hA, hfar, hnear,
    hplateau, ?_, ?_⟩
  · intro e p hp
    have he := hfix (openEndMap (d := d) e p) ⟨e, p, hp, rfl⟩
    refine ⟨he, ?_⟩
    intro v
    rw [he]
    exact hend e p hp v
  intro L U hU hL a
  have ha : ∀ x ∈ U, ContDiffAt ℝ ∞ a x := smooth_covector b hb L U hU hL
  obtain ⟨B, hB, hread, hnormal, hinv⟩ := smooth_extension a U ha
  refine ⟨fun x hx => (ha x hx).contDiffWithinAt, B, hB, hread, hnormal, hinv, ?_⟩
  intro ν C z hz haxis hx hfactor D
  obtain ⟨hcoordinates, hfixed⟩ := axis_fixed ν z haxis
  have hsrc : z ∈ C.chart.source := by
    change normalUniformizingCoordinates ν z ∈ C.chart.source at hz
    rwa [hfixed] at hz
  have hcenter : D z ∈ range (Completion.surfaceMap d) := by
    change C.chart (normalUniformizingCoordinates ν z) ∈ range (Completion.surfaceMap d)
    rw [hfixed]
    exact (C.surface_iff z hsrc).mpr hcoordinates
  have hc : ContinuousAt D z := by
    have harg : normalUniformizingCoordinates ν z ∈ C.chart.source := hz
    exact (C.chart.continuousAt harg).comp (normalUniformizingCoordinates_continuous ν).continuousAt
  have hmap : Tendsto (normalUniformizingCoordinates ν) (𝓝 z) (𝓝 z) := by
    have h := (normalUniformizingCoordinates_continuous ν).tendsto z
    rwa [hfixed] at h
  have heq : P ∘ D =ᶠ[𝓝 z] (L ∘ baseCoordinates) := by
    filter_upwards [hmap.eventually hfactor] with w hw
    change P (C.chart (normalUniformizingCoordinates ν w)) =
      L (baseCoordinates (normalUniformizingCoordinates ν w)) at hw
    rw [base_unchanged] at hw
    exact hw
  have hgerm : ∀ᶠ w in 𝓝 z, P ∘ D =ᶠ[𝓝 w] (L ∘ baseCoordinates) :=
    Filter.Eventually.eventually_nhds heq
  have hbase : ContDiff ℝ ∞ baseCoordinates := firstPair.contDiff
  have hpre : IsOpen (baseCoordinates ⁻¹' U) := hU.preimage hbase.continuous
  have hD : ∀ᶠ w in 𝓝 z, D w ∈ V :=
    hc.preimage_mem_nhds (hop.mem_nhds (hsub hcenter))
  have hnb : ∀ᶠ w in 𝓝 z, w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧
      baseCoordinates w ∈ U ∧ P ∘ D =ᶠ[𝓝 w] (L ∘ baseCoordinates) := by
    filter_upwards [(uniformizingSource_isOpen G ν C).mem_nhds hz,
      hD, hpre.mem_nhds hx, hgerm] with w hs' hv hu he
    exact ⟨hs', hv, hu, he⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hnb
  refine ⟨r, hr, ?_⟩
  intro w hw
  obtain ⟨hs', hv, hu, he⟩ := hball hw
  have hLw := hL.contMDiffAt (hU.mem_nhds hu)
  have hsmooth : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w :=
    (hLw.comp w hbase.contMDiff.contMDiffAt).congr_of_eventuallyEq he
  have hBw : ContDiffAt ℝ ∞ B w := hB.contDiffAt (hpre.mem_nhds hu)
  refine ⟨hs', hv, hu, he.self_of_nhds, hsmooth, hBw, ?_⟩
  intro hn u
  have hDw : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) D w :=
    (uniformizingMap_contMDiffAt G ν C hs' hn).mdifferentiableAt (by simp)
  have hPw : MDifferentiableAt (𝓡 4) (𝓡 4) P (D w) :=
    (hP.contMDiffAt (hO.mem_nhds (hcl (subset_closure hv)))).mdifferentiableAt (by simp)
  have hAw : A (D w) = R (D w) := (hnear _ (subset_closure hv)).2
  rw [hread]
  exact off_axis_evaluation b A P D L w hAw hPw hDw
    (hLw.mdifferentiableAt (by simp)) he u

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (O : Set (Completion.Ambient d)), IsOpen O →
    range (Completion.surfaceMap d) ⊆ O →
    ∀ P : Completion.Ambient d → Completion.Ambient d,
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∀ F : Bool → ∀ x : UnitS3, TangentSpace (𝓡 3) x →L[ℝ] ℝ,
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      openEndMap (d := d) e p ∈ O →
      b (openEndMap (d := d) e p) = R (openEndMap (d := d) e p)) →
    (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ v : TangentSpace Completion.ambientEndModel p,
        b (openEndMap (d := d) e p)
          (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
            F e p.1 v.1) →
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        A (openEndMap (d := d) e p) = b (openEndMap (d := d) e p) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          A (openEndMap (d := d) e p)
            (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p v) =
              F e p.1 v.1) ∧
      ∀ (L : Model 2 → Completion.Ambient d) (U : Set (Model 2)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L U →
        let a := fun y : Model 2 => (b (L y)).comp
          ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
        ContDiffOn ℝ ∞ a U ∧
        ∃ B : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (baseCoordinates ⁻¹' U) ∧
          (∀ w u, B w u = a (baseCoordinates w) (baseCoordinates u)) ∧
          (∀ w v, B w (normalInclusion v) = 0) ∧
          (∀ ν w, B (normalUniformizingCoordinates ν w) = B w) ∧
          ∀ (ν : ℕ) (C : AdaptedNormalChart G) (z : Model 4),
            z ∈ uniformizingSource G ν C → normalProjection z = 0 →
            baseCoordinates z ∈ U →
            (∀ᶠ w in 𝓝 z, P (C.chart w) = L (baseCoordinates w)) →
            let D := uniformizingMap G ν C
            ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
              w ∈ uniformizingSource G ν C ∧ D w ∈ V ∧ baseCoordinates w ∈ U ∧
              P (D w) = L (baseCoordinates w) ∧
              ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (P ∘ D) w ∧
              ContDiffAt ℝ ∞ B w ∧
              (normalProjection w ≠ 0 → ∀ u : Model 4,
                A (D w) (uniformizingDerivative G ν C w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)) = B w u) := theSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis

end KnotHolonomy.ProofExecution20261113.OriginalTheSameReplacementKeepsBothEndsAndExtendsTheCovectorAcrossTheAxis
