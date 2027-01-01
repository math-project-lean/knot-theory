import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry

/-! The unchanged EndReferenceCondition in the literal physical end
frame. The original extended endSection is differentiated only on the
actual open preimage of the physical complement. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
open KnotHolonomy.FullContracts20261013 ASDSectors
open NativeEndFrameRegularity NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def endSource (side : Bool) : TopologicalSpace.Opens (UnitS3 × Completion.PositiveTime) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ⟨{p | ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)},
    G.complementOpen.isOpen.preimage (actualOpenEnd_isImmersion G side).contMDiff.continuous⟩

def endSourcePoint (side : Bool) (p : endSource (G := G) side) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side p.val p.property

theorem endSourcePoint_contMDiff (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (endSourcePoint (G := G) side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen (endSourcePoint (G := G) side)).mp
  exact (actualOpenEnd_isImmersion G side).contMDiff.comp contMDiff_subtype_val

def endBaseExtension (side : Bool) (anchor : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime) : ASDGeometry.Complement G := by
  classical
  exact if hp : p ∈ endSource (G := G) side then ASDGeometry.endPoint G side p hp else anchor

theorem endBaseExtension_apply (side : Bool) (anchor : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    endBaseExtension (G := G) side anchor p = ASDGeometry.endPoint G side p hp := by
  have hp' : p ∈ endSource (G := G) side := hp
  simp only [endBaseExtension, dif_pos hp']

theorem endBaseExtension_contMDiffAt (side : Bool) (anchor : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ (endBaseExtension (G := G) side anchor) p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let pp : endSource (G := G) side := ⟨p,hp⟩
  have hsub : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞
      (fun y : endSource (G := G) side => endBaseExtension (G := G) side anchor y.val) pp := by
    apply (endSourcePoint_contMDiff (G := G) side pp).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => endBaseExtension_apply (G := G) side anchor y.val y.property)
  exact contMDiffAt_subtype_iff.mp hsub

theorem endSection_contMDiffAt (side : Bool) (s : ASDConfiguration.Section E)
    (hs : ASDConfiguration.SmoothSection E s)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞ (ASDReference.endSection E side s) p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  have hq : q.val ∈ actualEndOpen G side := ⟨p,rfl⟩
  have hc := endCoefficient_contMDiffAt E side s hs q hq
  have hc' : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
      (fun x => ASDReference.endCoefficient E side x (s x)) (endBaseExtension (G := G) side q p) := by
    rw [endBaseExtension_apply (G := G) side q p hp]
    exact hc
  apply (hc'.comp p (endBaseExtension_contMDiffAt (G := G) side q p hp)).congr_of_eventuallyEq
  filter_upwards [(endSource (G := G) side).isOpen.mem_nhds hp] with y hy
  have hy' : ASDGeometry.openEndMap (d := d) side y ∉ range (Completion.surfaceMap d) := hy
  simp only [Function.comp_apply, ASDReference.endSection, dif_pos hy']
  exact congrArg (fun x : ASDGeometry.Complement G => ASDReference.endCoefficient E side x (s x))
    (endBaseExtension_apply (G := G) side q y hy').symm

theorem endSection_endParameter (side : Bool) (anchor : physicalEndOpen G side)
    (s : ASDConfiguration.Section E) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    ASDReference.endSection E side s (endParameter G side anchor q) =
      ASDReference.endCoefficient E side q (s q) := by
  simp only [ASDReference.endSection, dif_pos (endParameter_offAxis G side anchor q hq)]
  exact congrArg (fun x : ASDGeometry.Complement G => ASDReference.endCoefficient E side x (s x))
    (endPoint_endParameter G side anchor q hq)

/-- The end parameter and the physical derivative use the SAME original
section, with the actual inverse-end derivative in the chain rule. -/
theorem endSection_mvfderiv_endParameter (side : Bool) (anchor : physicalEndOpen G side)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s)
      (endParameter G side anchor q)
      (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X) =
    mvfderiv (𝓡 4) (fun x => ASDReference.endCoefficient E side x (s x)) q X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he : ASDReference.endSection E side s ∘ endParameter G side anchor =ᶠ[𝓝 q]
      (fun x => ASDReference.endCoefficient E side x (s x)) := by
    filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with x hx
    exact endSection_endParameter E side anchor s x hx
  have hd : mvfderiv (𝓡 4)
      (ASDReference.endSection E side s ∘ endParameter G side anchor) q =
      mvfderiv (𝓡 4) (fun x => ASDReference.endCoefficient E side x (s x)) q := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
    ext v
    rfl
  have hs' := (endSection_contMDiffAt E side s hs (endParameter G side anchor q)
    (endParameter_offAxis G side anchor q hq)).mdifferentiableAt (by simp)
  have hp := (endParameter_contMDiffAt G side anchor q hq).mdifferentiableAt (by simp)
  rw [mvfderiv_comp q hs' hp] at hd
  exact congrArg (fun L => L X) hd

/-- The exact original product-end connection law, now in a physical
chart and with the actual boundary projection. In particular no temporal
term or independent connection is introduced. -/
theorem originalEndReference_physical
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E)
    (hA : ASDReference.EndReferenceCondition E B A)
    (side : Bool) (anchor : physicalEndOpen G side)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDReference.endCoefficient E side q (A.val.val s q X) =
      mvfderiv (𝓡 4) (fun x => ASDReference.endCoefficient E side x (s x)) q X +
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((B side).val (endBoundary G side anchor q)
          (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X)) i j *
            ASDReference.endCoefficient E side q (s q) j) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hp : 1 < (endParameter G side anchor q).2.val := by
    rw [endParameter_time G side anchor q hq]
    exact ht
  have h := hA side s hs (endParameter G side anchor q) hp
    (endParameter_offAxis G side anchor q hq)
    (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter G side anchor) q X)
  rw [endParameter_mfderiv_endVector G side anchor q hq X,
    endPoint_endParameter G side anchor q hq,
    endSection_mvfderiv_endParameter E side anchor s hs q hq X,
    endSection_endParameter E side anchor s q hq,
    endBoundary_mfderiv_endSpatialVector G side anchor q hq X,
    ← endBoundary_eq G side anchor q hq] at h
  exact h

#print axioms endSection_mvfderiv_endParameter
#print axioms originalEndReference_physical

end KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
