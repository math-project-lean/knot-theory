import KnotHolonomy.ProofExecution20261113.OriginalDifferentiatedRotationIntertwinesNormalConnections
import KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDNormalConventions
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection
open OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts
open OriginalDifferentiatedRotationIntertwinesNormalConnections

namespace KnotHolonomy.ProofExecution20261113.OriginalFrameTransitionSatisfiesTheNormalConnectionLaw

section Chart

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 2) P]

-- A velocity computed in the target coordinates must represent the same
-- tangent vector as the velocity in the source coordinates. Compare
-- their underlying vectors before transporting the covector.
set_option maxHeartbeats 900000 in
private theorem sameVelocity
    (χ ψ : Model 2 → P)
    (x : Model 2) (b : Model 2 → Model 2)
    (hb : DifferentiableAt ℝ b x)
    (hψ : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) ψ (b x))
    (he : ψ ∘ b =ᶠ[𝓝 x] χ) :
    ∀ Z : Model 2,
      (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z) : Model 2) =
      mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ψ (b x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b x)).symm (fderiv ℝ b x Z)) := by
  have hbm : MDifferentiableAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) b x :=
    hb.mdifferentiableAt
  have hd := he.symm.mfderiv_eq (I := 𝓘(ℝ, Model 2)) (I' := 𝓡 2)
  intro Z
  rw [hd, mfderiv_comp x hψ hbm, mfderiv_eq_fderiv]
  rfl

-- Use equality of the foot points to compare evaluations in the
-- dependent tangent bundle. No choice of trivialization of TP is made.
set_option maxHeartbeats 400000 in
private theorem sameEvaluation
    (α : ∀ p : P, TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (p q : P) (he : q = p)
    (X : TangentSpace (𝓡 2) p) (Y : TangentSpace (𝓡 2) q)
    (h : (X : Model 2) = Y) :
    α q Y = α p X := by
  subst q
  exact congrArg (fun v => α p v) h.symm

-- The coefficient at b x acts on db Z. Read it using the target's
-- own chart and move the result to the source point χ x.
set_option maxHeartbeats 900000 in
private theorem targetCoefficient
    (χ ψ : Model 2 → P)
    (α : ∀ p : P, TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (x : Model 2) (b : Model 2 → Model 2)
    (hb : DifferentiableAt ℝ b x)
    (hψ : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) ψ (b x))
    (he : ψ ∘ b =ᶠ[𝓝 x] χ)
    (hA : ∀ w : Model 2, A (b x) w =
      α (ψ (b x)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ψ (b x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b x)).symm w))) :
    ∀ Z : Model 2, A (b x) (fderiv ℝ b x Z) =
      α (χ x) (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)) := by
  intro Z
  let X := mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)
  let Y := mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ψ (b x)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (b x)).symm (fderiv ℝ b x Z))
  have hXY : (X : Model 2) = Y := sameVelocity χ ψ x b hb hψ he Z
  exact (hA (fderiv ℝ b x Z)).trans
    (sameEvaluation α (χ x) (ψ (b x)) he.eq_of_nhds X Y hXY)

-- The entries of the actual frame transition are smooth only on the
-- common frame domain. This suffices for the ordinary derivative of
-- either entry pulled back by the source chart.
set_option maxHeartbeats 700000 in
private theorem pullEntry
    (χ : Model 2 → P) (x : Model 2)
    (hχ : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) χ x)
    (S : Set P) (hS : S ∈ 𝓝 (χ x))
    (u : P → ℝ) (hu : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ u S) :
    DifferentiableAt ℝ (u ∘ χ) x ∧
    ∀ Z : Model 2,
      fderiv ℝ (u ∘ χ) x Z =
        mvfderiv (𝓡 2) u (χ x) (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)) := by
  have hd := (hu.contMDiffAt hS).mdifferentiableAt (by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hd.comp x hχ), ?_⟩
  intro Z
  have h := mvfderiv_comp_apply x hd hχ
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)
  rw [mvfderiv_eq_fderiv] at h
  exact h

-- Use both rows of the first column. The target/source order is
-- reversed in the second row, as required for a positive rotation.
set_option maxHeartbeats 900000 in
private theorem columnDerivative
    (χ : Model 2 → P) (x : Model 2)
    (hχ : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) χ x)
    (S : Set P) (hS : S ∈ 𝓝 (χ x))
    (u v : P → ℝ)
    (hu : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ u S)
    (hv : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ v S)
    (αT αS : TangentSpace (𝓡 2) (χ x) →L[ℝ] ℝ)
    (aT aS : Model 2 → ℝ)
    (hT : ∀ Z : Model 2, aT Z =
      αT (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)))
    (hS' : ∀ Z : Model 2, aS Z =
      αS (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)))
    (hd : ∀ X : TangentSpace (𝓡 2) (χ x),
      mvfderiv (𝓡 2) u (χ x) X = (αT X - αS X) * v (χ x) ∧
      mvfderiv (𝓡 2) v (χ x) X = (αS X - αT X) * u (χ x)) :
    DifferentiableAt ℝ (u ∘ χ) x ∧ DifferentiableAt ℝ (v ∘ χ) x ∧
    ∀ Z : Model 2, fderiv ℝ (u ∘ χ) x Z = (aT Z - aS Z) * v (χ x) ∧
      fderiv ℝ (v ∘ χ) x Z = (aS Z - aT Z) * u (χ x) := by
  obtain ⟨hdu, hU⟩ := pullEntry χ x hχ S hS u hu
  obtain ⟨hdv, hV⟩ := pullEntry χ x hχ S hS v hv
  refine ⟨hdu, hdv, ?_⟩
  intro Z
  rw [hU Z, hV Z, hT Z, hS' Z]
  exact hd (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z))

end Chart

-- Restrict the smooth surface charts to the supplied open sets. The
-- germ of the base change puts the source point in the target frame
-- domain as well, independently of any global definition of b.
set_option maxHeartbeats 900000 in
private theorem overlapPoint :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d) (W : Completion.Surface d → Set (Model 2)),
    (∀ a, IsOpen (W a) ∧ W a ⊆ (surfaceChart d a).source) →
    ∀ (x : Model 2) (b : Model 2 → Model 2),
      x ∈ W s → b x ∈ W t →
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s →
      let S := localBaseSet d t ∩ localBaseSet d s
      let p := surfaceChart d s x
      MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) (surfaceChart d s) x ∧
      MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) (surfaceChart d t) (b x) ∧
      p ∈ S ∧ S ∈ 𝓝 p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro s t W hW x b hx hy he
  have hchart : ∀ a, ∀ y ∈ W a,
      MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) (surfaceChart d a) y ∧
      surfaceChart d a y ∈ localBaseSet d a := by
    intro a y h
    obtain ⟨ho, hs⟩ := hW a
    have hχ := (surfaceChart_spec d a).2.2.1.mono hs
    refine ⟨(hχ.contMDiffAt (ho.mem_nhds h)).mdifferentiableAt (by simp), ?_⟩
    rw [← (surfaceChart_spec d a).1]
    exact (surfaceChart d a).mapsTo (hs h)
  obtain ⟨hχ, hs⟩ := hchart s x hx
  obtain ⟨hψ, ht⟩ := hchart t (b x) hy
  have hpoint : surfaceChart d t (b x) = surfaceChart d s x := he.eq_of_nhds
  rw [hpoint] at ht
  have ho := (localBaseSet_isOpen d t).inter (localBaseSet_isOpen d s)
  exact ⟨hχ, hψ, ⟨ht, hs⟩, ho.mem_nhds ⟨ht, hs⟩⟩

-- Extract the unit norm and both scalar derivatives directly from
-- the oriented frame and its metric connection. The angular identity
-- alone would not give the individual derivatives used below.
set_option maxHeartbeats 900000 in
private theorem actualColumn :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (s t : Completion.Surface d) (x : Model 2),
    let χ := surfaceChart d s
    let S := localBaseSet d t ∩ localBaseSet d s
    let X := fun Z => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm Z)
    MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) χ x →
    χ x ∈ S → S ∈ 𝓝 (χ x) →
    ∀ aT aS : Model 2 → ℝ,
      (∀ Z, aT Z = α t (χ x) (X Z)) →
      (∀ Z, aS Z = α s (χ x) (X Z)) →
      let u := fun y => frameTransition d t s (χ y) 0 0
      let v := fun y => frameTransition d t s (χ y) 1 0
      u x ^ 2 + v x ^ 2 = 1 ∧
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
      ∀ Z : Model 2, fderiv ℝ u x Z = (aT Z - aS Z) * v x ∧
        fderiv ℝ v x Z = (aS Z - aT Z) * u x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro s t x hχ hp hS aT aS hT hS'
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  let χ := surfaceChart d s
  let S := localBaseSet d t ∩ localBaseSet d s
  let u := fun p => frameTransition d t s p 0 0
  let v := fun p => frameTransition d t s p 1 0
  have hframe := frameTransition_spec d t s
  have hnorm : u (χ x) ^ 2 + v (χ x) ^ 2 = 1 :=
    (hframe.2 (χ x) hp).2.2.2.2
  have hconn :=
    (normal_angular_coefficients_are_smooth_in_surface_charts d).2.2 t s (χ x) hp
  refine ⟨hnorm, ?_⟩
  exact columnDerivative χ x hχ S hS u v (hframe.1 0 0) (hframe.1 1 0)
    (α t (χ x)) (α s (χ x)) aT aS hT hS'
    (fun X => ⟨(hconn X).1, (hconn X).2.1⟩)

-- Here g is read in the target basis and applied to vectors expressed
-- in the source basis. Thus the matrix entries have indices t, s.
set_option maxHeartbeats 900000 in
theorem frameTransitionConnectionLaw :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (s t : Completion.Surface d) (W : Completion.Surface d → Set (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) →
    ∀ (x : Model 2) (b : Model 2 → Model 2) (g : Model 2 → Model 2 →L[ℝ] Model 2),
      x ∈ W s → DifferentiableAt ℝ b x → b x ∈ W t →
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s →
      let u := fun y => frameTransition d t s (surfaceChart d s y) 0 0
      let v := fun y => frameTransition d t s (surfaceChart d s y) 1 0
      (∀ᶠ y in 𝓝 x, ∀ w : Model 2, g y w 0 = u y * w 0 - v y * w 1 ∧
        g y w 1 = v y * w 0 + u y * w 1) →
      PositiveOrthogonal (g x) ∧ ∀ Z w : Model 2,
        (fderiv ℝ g x Z) w + (A t (b x) (fderiv ℝ b x Z)) • normalQuarterTurn (g x w) =
          (A s x Z) • g x (normalQuarterTurn w) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro s t W A hW x b g hx hb hy he hg
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  let χ := surfaceChart d s
  let ψ := surfaceChart d t
  let aT := fun Z : Model 2 => A t (b x) (fderiv ℝ b x Z)
  let aS := fun Z : Model 2 => A s x Z
  let u := fun y => frameTransition d t s (χ y) 0 0
  let v := fun y => frameTransition d t s (χ y) 1 0
  obtain ⟨hχ, hψ, hp, hS⟩ := overlapPoint d s t W
    (fun a => ⟨(hW a).1, (hW a).2.1⟩) x b hx hy he
  have hT := targetCoefficient χ ψ (α t) (A t) x b hb hψ he
    ((hW t).2.2 (b x) hy)
  have hsrc := (hW s).2.2 x hx
  obtain ⟨hnorm, hu, hv, hspeed⟩ :=
    actualColumn d s t x hχ hp hS aT aS hT hsrc
  exact rotationConnectionLaw x g u v aT aS hg hnorm hu hv hspeed

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (s t : Completion.Surface d) (W : Completion.Surface d → Set (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
    (∀ a : Completion.Surface d,
      let χ := surfaceChart d a
      let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      IsOpen (W a) ∧ W a ⊆ χ.source ∧
        ∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) →
    ∀ (x : Model 2) (b : Model 2 → Model 2) (g : Model 2 → Model 2 →L[ℝ] Model 2),
      x ∈ W s → DifferentiableAt ℝ b x → b x ∈ W t →
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s →
      let u := fun y => frameTransition d t s (surfaceChart d s y) 0 0
      let v := fun y => frameTransition d t s (surfaceChart d s y) 1 0
      (∀ᶠ y in 𝓝 x, ∀ w : Model 2, g y w 0 = u y * w 0 - v y * w 1 ∧
        g y w 1 = v y * w 0 + u y * w 1) →
      PositiveOrthogonal (g x) ∧ ∀ Z w : Model 2,
        (fderiv ℝ g x Z) w + (A t (b x) (fderiv ℝ b x Z)) • normalQuarterTurn (g x w) =
          (A s x Z) • g x (normalQuarterTurn w) := frameTransitionConnectionLaw

end KnotHolonomy.ProofExecution20261113.OriginalFrameTransitionSatisfiesTheNormalConnectionLaw
