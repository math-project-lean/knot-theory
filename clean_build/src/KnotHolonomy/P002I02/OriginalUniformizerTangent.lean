import KnotHolonomy.FullContracts20261013.ASDAdjoint

/-! Actual base-arrow chain rule on the original radius-preserving covers.
Only original chart/transition data and genuine off-axis membership enter.
No tangent transformation formula is supplied as a hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}

theorem originalOffAxis_normalProjection_ne_zero
    (C : ASDAdjoint.OrbifoldChart E nu omega)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart) :
    ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hn
  apply z.property.2
  apply (C.chart.surface_iff (ASDGeometry.normalUniformizingCoordinates nu z.val)
    z.property.1).2
  have hm : ASDGeometry.normalUniformizingCoordinates nu z.val =
      ASDGeometry.tangentialProjection z.val := by
    simp [ASDGeometry.normalUniformizingCoordinates, hn,
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]
  rw [hm]
  constructor <;> simp [ASDGeometry.tangentialProjection]

/-- The actual ambient cover differential follows the original transition.
Both target tangent fibers lie over the same point by F.base_agreement. -/
theorem originalOverlap_uniformizingDerivative
    (C C' : ASDAdjoint.OrbifoldChart E nu omega)
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
    (hz : z.val ∈ F.change.source)
    (w : ASDAdjoint.OffAxisSource (G := G) nu C'.chart)
    (hw : w.val = F.change z.val) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.uniformizingDerivative G nu C'.chart w.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm
          (fderiv ℝ F.change z.val v)) =
      ASDGeometry.uniformizingDerivative G nu C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  have hn : ASDGeometry.normalProjection (F.change z.val) ≠ 0 := by
    rw [← hw]
    exact originalOffAxis_normalProjection_ne_zero E C' w
  have ht := (ASDGeometry.uniformizingMap_contMDiffAt G nu C'.chart
    (F.target_subset (F.change.map_source hz)) hn).mdifferentiableAt (by simp)
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).contMDiffAt.mdifferentiableAt
    (by simp)
  have he : (ASDGeometry.uniformizingMap G nu C'.chart ∘ F.change) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G nu C.chart :=
    Filter.eventuallyEq_of_mem (F.change.open_source.mem_nhds hz)
      (fun y hy => F.base_agreement y hy)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z.val ht hf] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd
  rw [mfderiv_eq_fderiv] at hv
  rw [hw]
  change ASDGeometry.uniformizingDerivative G nu C'.chart (F.change z.val)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F.change z.val)).symm
        (fderiv ℝ F.change z.val v)) = _
  exact hv

/-- Equality transport in the actual complement tangent fiber. The equality
of base points is essential to the mathematical use of this identity. -/
theorem originalComplementTangent_transport
    {x y : ASDGeometry.Complement G} (h : x = y) (v : TangentSpace (𝓡 4) x) :
    (show TangentSpace (𝓡 4) y from h ▸ v) = v := by
  cases h
  rfl

/-- The original cover tangent, including the actual inverse derivative of
the complement inclusion, follows the actual coordinate-arrow derivative. -/
theorem originalOverlap_coverTangent
    (C C' : ASDAdjoint.OrbifoldChart E nu omega)
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
    (hz : z.val ∈ F.change.source)
    (w : ASDAdjoint.OffAxisSource (G := G) nu C'.chart)
    (hw : w.val = F.change z.val) (v : Model 4) :
    let hbase : ASDAdjoint.coverPoint nu C'.chart w = ASDAdjoint.coverPoint nu C.chart z :=
      Subtype.ext ((congrArg (ASDGeometry.uniformizingMap G nu C'.chart) hw).trans
        (F.base_agreement z.val hz))
    (hbase.symm ▸ ASDAdjoint.coverTangent nu C.chart z v) =
      ASDAdjoint.coverTangent nu C'.chart w (fderiv ℝ F.change z.val v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let hbase : ASDAdjoint.coverPoint nu C'.chart w = ASDAdjoint.coverPoint nu C.chart z :=
    Subtype.ext ((congrArg (ASDGeometry.uniformizingMap G nu C'.chart) hw).trans
      (F.base_agreement z.val hz))
  change (hbase.symm ▸ ASDAdjoint.coverTangent nu C.chart z v) = _
  refine (originalComplementTangent_transport (G := G) hbase.symm
    (ASDAdjoint.coverTangent nu C.chart z v)).trans ?_
  change ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C.chart z)
      (ASDGeometry.uniformizingDerivative G nu C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
    ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C'.chart w)
      (ASDGeometry.uniformizingDerivative G nu C'.chart w.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm
          (fderiv ℝ F.change z.val v)))
  rw [hbase]
  exact congrArg (ASDGeometry.inclusionDerivativeInverse G
    (ASDAdjoint.coverPoint nu C.chart z))
    (originalOverlap_uniformizingDerivative E C C' F z hz w hw v).symm

/-- The original deck coordinates, bundled as their actual constant linear
map. The rotation is the original CompatibleCover rotation and convention. -/
def originalDeckLinearMap (nu : ℕ) (k : ℤ) : Model 4 →L[ℝ] Model 4 :=
  ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
    ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
      (ASDAdjoint.deckCircle nu k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ASDGeometry.normalProjection)

theorem originalDeckLinearMap_apply (nu : ℕ) (k : ℤ) (z : Model 4) :
    originalDeckLinearMap nu k z = ASDAdjoint.deckCoordinates nu k z := rfl

theorem originalDeck_uniformizingDerivative
    (C : ASDAdjoint.OrbifoldChart E nu omega) (k : ℤ)
    (z w : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
    (hw : w.val = ASDAdjoint.deckCoordinates nu k z.val) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.uniformizingDerivative G nu C.chart w.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm
          (originalDeckLinearMap nu k v)) =
      ASDGeometry.uniformizingDerivative G nu C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  have hn : ASDGeometry.normalProjection (ASDAdjoint.deckCoordinates nu k z.val) ≠ 0 := by
    rw [← hw]
    exact originalOffAxis_normalProjection_ne_zero E C w
  have ht := (ASDGeometry.uniformizingMap_contMDiffAt G nu C.chart
    (C.deck_source k z.val z.property.1) hn).mdifferentiableAt (by simp)
  have hsm : ContDiff ℝ ∞ (ASDAdjoint.deckCoordinates nu k) :=
    (originalDeckLinearMap nu k).contDiff
  have hf : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
      (ASDAdjoint.deckCoordinates nu k) z.val :=
    hsm.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have he : (ASDGeometry.uniformizingMap G nu C.chart ∘ ASDAdjoint.deckCoordinates nu k)
      =ᶠ[𝓝 z.val] ASDGeometry.uniformizingMap G nu C.chart :=
    Filter.eventuallyEq_of_mem (C.uniformizing_open.mem_nhds z.property.1)
      (fun y hy => C.deck_base k y hy)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z.val ht hf] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd
  rw [mfderiv_eq_fderiv] at hv
  have hfderiv : fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z.val =
      originalDeckLinearMap nu k :=
    (originalDeckLinearMap nu k).hasFDerivAt.fderiv
  rw [hfderiv] at hv
  rw [hw]
  exact hv

theorem originalDeck_coverTangent
    (C : ASDAdjoint.OrbifoldChart E nu omega) (k : ℤ)
    (z w : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
    (hw : w.val = ASDAdjoint.deckCoordinates nu k z.val) (v : Model 4) :
    let hbase : ASDAdjoint.coverPoint nu C.chart w = ASDAdjoint.coverPoint nu C.chart z :=
      Subtype.ext ((congrArg (ASDGeometry.uniformizingMap G nu C.chart) hw).trans
        (C.deck_base k z.val z.property.1))
    (hbase.symm ▸ ASDAdjoint.coverTangent nu C.chart z v) =
      ASDAdjoint.coverTangent nu C.chart w (originalDeckLinearMap nu k v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let hbase : ASDAdjoint.coverPoint nu C.chart w = ASDAdjoint.coverPoint nu C.chart z :=
    Subtype.ext ((congrArg (ASDGeometry.uniformizingMap G nu C.chart) hw).trans
      (C.deck_base k z.val z.property.1))
  change (hbase.symm ▸ ASDAdjoint.coverTangent nu C.chart z v) = _
  refine (originalComplementTangent_transport (G := G) hbase.symm
    (ASDAdjoint.coverTangent nu C.chart z v)).trans ?_
  change ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C.chart z)
      (ASDGeometry.uniformizingDerivative G nu C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
    ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C.chart w)
      (ASDGeometry.uniformizingDerivative G nu C.chart w.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm
          (originalDeckLinearMap nu k v)))
  rw [hbase]
  exact congrArg (ASDGeometry.inclusionDerivativeInverse G
    (ASDAdjoint.coverPoint nu C.chart z))
    (originalDeck_uniformizingDerivative E C k z w hw v).symm

#print axioms originalOffAxis_normalProjection_ne_zero
#print axioms originalOverlap_uniformizingDerivative
#print axioms originalComplementTangent_transport
#print axioms originalOverlap_coverTangent
#print axioms originalDeckLinearMap
#print axioms originalDeckLinearMap_apply
#print axioms originalDeck_uniformizingDerivative
#print axioms originalDeck_coverTangent

end KnotHolonomy.P002I02
