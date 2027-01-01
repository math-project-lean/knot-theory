import KnotHolonomy.ContractRevision20261029.ActualNormalReferenceDifference

/-!
Restriction of the proved native parallel-residue identity to the original
complement. The literal i(2P-Id) is differentiated at interior points of the
actual reduction neighborhood, using actual local section germs. The singular
reference and the physical ambient reference are not replaced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026
open NativeActualComplementSectionExtension NativeActualComplementConnectionRestriction
open NativeActualComplementSU2Connection
open KnotHolonomy.ContractRevision20261029.ActualParallelResidueDifferential

namespace KnotHolonomy.ContractRevision20261029.ActualComplementNormalResidue
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
attribute [local instance] Classical.propDecidable

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- Local smooth ambient sections restrict smoothly to the SAME open
complement, in its original pullback bundle charts. -/
theorem ambientSection_restrict_smoothOn
    (U : Set (Ambient d)) (hU : IsOpen U)
    (t : (y : Ambient d) → E.AmbientFiber y)
    (ht : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (t y) : TotalSpace SU2Model E.AmbientFiber)) U) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q : ASDGeometry.Complement G =>
        (TotalSpace.mk' SU2Model q (t q.val) : TotalSpace SU2Model E.Fiber))
      {q | q.val ∈ U} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro q hqU
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  let inc : C(ASDGeometry.Complement G, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model
      ((inc : ASDGeometry.Complement G → Ambient d) *ᵖ E.AmbientFiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hq : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt
  have htotal : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun r : ASDGeometry.Complement G =>
        (TotalSpace.mk' SU2Model r.val (t r.val) : TotalSpace SU2Model E.AmbientFiber)) q :=
    (ht.contMDiffAt (hU.mem_nhds hqU)).comp q hi
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun r : ASDGeometry.Complement G =>
      (TotalSpace.mk' SU2Model r.val (t r.val) : TotalSpace SU2Model E.AmbientFiber))
    (x₀ := q) (e.mem_source.mpr hq)).mp htotal).2
  apply (ep.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun r : ASDGeometry.Complement G =>
      (TotalSpace.mk' SU2Model r (t r.val) : TotalSpace SU2Model E.Fiber))
    (x₀ := q) (ep.mem_source.mpr hq)).mpr
  exact ⟨contMDiffAt_id, hc⟩

variable (R : NormalReduction E)

/-- Only a totalization outside R.neighborhood; all derivative claims below
are on its actual open interior. -/
def complementResidueSection (s : ASDConfiguration.Section E)
    (q : ASDGeometry.Complement G) : E.Fiber q :=
  if hq : q.val ∈ R.neighborhood then residueAction E R ⟨q.val, hq⟩ (s q) else 0

theorem complementResidueSection_apply (s : ASDConfiguration.Section E)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood) :
    complementResidueSection G E R s q = residueAction E R ⟨q.val, hq⟩ (s q) := by
  simp only [complementResidueSection, dif_pos hq]

/-- The same actual residue acts smoothly on every original smooth
complement section, throughout the original normal neighborhood. -/
theorem complementResidueSection_smoothOn
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (TotalSpace.mk' SU2Model q (complementResidueSection G E R s q) :
        TotalSpace SU2Model E.Fiber)) {q | q.val ∈ R.neighborhood} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hU : IsOpen {q : ASDGeometry.Complement G | q.val ∈ R.neighborhood} :=
    R.neighborhood.isOpen.preimage continuous_subtype_val
  intro q hq
  obtain ⟨t, ht, hg⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  have hp := ambientSection_restrict_smoothOn G E R.neighborhood R.neighborhood.isOpen
    (residueSection G E R t) (residueSection_smoothOn G E R t ht)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hp.contMDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt hg, hU.mem_nhds hq] with p hpt hpR
  have hts : t p.val = s p := hpt.trans (actualComplementZeroExtension_apply G E s p)
  apply congrArg (fun z : E.Fiber p =>
    (TotalSpace.mk' SU2Model p z : TotalSpace SU2Model E.Fiber))
  rw [complementResidueSection_apply G E R s p hpR,
    residueSection_apply G E R t ⟨p.val, hpR⟩, hts]

/-- The original restricted native Abar differentiates the same residue
parallelly on every original smooth section and every actual tangent value.
The proof reuses the ambient native identity, not a prescribed derivative. -/
theorem restrictedConnection_residue_parallel
    (B : AmbientConnection E) (hB : AmbientSU2Condition E B)
    (hP : ParallelReduction E R B)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) q) :
    actualComplementConnection G E B (complementResidueSection G E R s) q v =
      residueAction E R ⟨q.val, hq⟩ (actualComplementConnection G E B s q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨t, ht, hg⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  have he : ∀ᶠ y in 𝓝 q.val,
      actualComplementZeroExtension G E (complementResidueSection G E R s) y =
        residueSection G E R t y := by
    filter_upwards [hg, R.neighborhood.isOpen.mem_nhds hq,
      G.complementOpen.isOpen.mem_nhds q.property] with y hy hyR hyC
    let p : ASDGeometry.Complement G := ⟨y, hyC⟩
    have hts : t y = s p := hy.trans (actualComplementZeroExtension_apply G E s p)
    rw [actualComplementZeroExtension_apply G E (complementResidueSection G E R s) p,
      complementResidueSection_apply G E R s p hyR,
      residueSection_apply G E R t ⟨y, hyR⟩, hts]
  have hp := residueSection_smoothOn G E R t ht
  have hpd := (hp.contMDiffAt (R.neighborhood.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hzd : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun y => (TotalSpace.mk' SU2Model y
        (actualComplementZeroExtension G E (complementResidueSection G E R s) y) :
          TotalSpace SU2Model E.AmbientFiber)) q.val := by
    apply hpd.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (fun z : E.AmbientFiber y =>
      (TotalSpace.mk' SU2Model y z : TotalSpace SU2Model E.AmbientFiber)) hy
  have hder := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hzd hpd Filter.univ_mem he
  erw [actualComplementConnection_apply G E B (complementResidueSection G E R s) q v,
    hder, residueSection_covariant G E R B hB hP t ht ⟨q.val, hq⟩]
  rw [restriction_apply_of_germ G E B s hs q t ht hg v]

#print axioms complementResidueSection_smoothOn
#print axioms restrictedConnection_residue_parallel
end KnotHolonomy.ContractRevision20261029.ActualComplementNormalResidue
end
