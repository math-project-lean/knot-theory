import KnotHolonomy.FullContracts20261013.ASDReference
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSupportBundle
import KnotHolonomy.ContractRevision20261026.NativeActualCutoffAngularRadialBundle
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/- Exact frozen non-import body 1. -/
section

/- Exact frozen non-import body 1. -/
section

/-!
Actual Hermitian line projectors in the given local bundle frames, followed
by their literal instantiation in BOTH original end framings of arbitrary E.
The physical Hermitian form is used throughout. A frame is not assumed to be
unitary away from the actual ends. Joint smoothness is deduced from the actual
norm-square field by polarization and the genuine smooth bundle atlas.

This constructs the real local/end suppliers needed for a later relative
extension. It does not supply a global nowhere-zero section, identify E with
the normal quotient, transport E along a deformation, or assert a reduction
on a neighborhood of the entire surface. Active unexecuted proof candidate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameFirstVector,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameFirstVector_ne_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_idempotent,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_hermitian,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_rank_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameInverseTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameQuadratic_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameFirstVector_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameFirstInner_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineCoefficient,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineCoefficient_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_coordinate,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFrameLineProjection_pullback_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedOuterProjector,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedInnerProjector,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedEndProjector_domains,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedOuterProjector_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedInnerProjector_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedEndProjector_fiber_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedEndProjector_joint_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedOuterProjector_pullback_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors.actualFramedInnerProjector_pullback_contMDiff
  ] do
    if env.contains name then
      throwError "Actual framed-end projector declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section LocalFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The actual first physical vector of the given local frame. -/
def actualFrameFirstVector (x : M) : B.Fiber x :=
  e.symmL ℂ x (EuclideanSpace.basisFun (Fin 2) ℂ 0)

theorem actualFrameFirstVector_ne_zero (x : M) (hx : x ∈ e.baseSet) :
    actualFrameFirstVector B e x ≠ 0 := by
  intro h
  have hi := e.continuousLinearMapAt_symmL (R := ℂ) hx
    (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  change e.continuousLinearMapAt ℂ x (actualFrameFirstVector B e x) =
    EuclideanSpace.basisFun (Fin 2) ℂ 0 at hi
  rw [h, map_zero] at hi
  have hn : (0 : ℝ) = 1 := by
    simpa only [norm_zero, OrthonormalBasis.norm_eq_one] using congrArg norm hi
  exact zero_ne_one hn

/-- Orthogonal projection onto the physical first line. The whole frame need
not be unitary on its open base set. -/
def actualFrameLineProjection (x : M) : B.Fiber x →L[ℂ] B.Fiber x :=
  (ℂ ∙ actualFrameFirstVector B e x).starProjection

theorem actualFrameLineProjection_apply (x : M) (v : B.Fiber x) :
    actualFrameLineProjection B e x v =
      (inner ℂ (actualFrameFirstVector B e x) v /
        ((‖actualFrameFirstVector B e x‖ ^ 2 : ℝ) : ℂ)) •
          actualFrameFirstVector B e x :=
  Submodule.starProjection_singleton ℂ v

theorem actualFrameLineProjection_idempotent (x : M) (v : B.Fiber x) :
    actualFrameLineProjection B e x (actualFrameLineProjection B e x v) =
      actualFrameLineProjection B e x v := by
  apply (Submodule.starProjection_eq_self_iff
    (K := ℂ ∙ actualFrameFirstVector B e x)).mpr
  exact Submodule.starProjection_apply_mem _ v

theorem actualFrameLineProjection_hermitian (x : M) (v w : B.Fiber x) :
    inner ℂ (actualFrameLineProjection B e x v) w =
      inner ℂ v (actualFrameLineProjection B e x w) :=
  Submodule.inner_starProjection_left_eq_right _ v w

theorem actualFrameLineProjection_rank_one (x : M) (hx : x ∈ e.baseSet) :
    Module.finrank ℂ (LinearMap.range (actualFrameLineProjection B e x).toLinearMap) = 1 := by
  change Module.finrank ℂ (ℂ ∙ actualFrameFirstVector B e x).starProjection.range = 1
  rw [Submodule.range_starProjection]
  exact finrank_span_singleton (actualFrameFirstVector_ne_zero B e x hx)

/-- Smooth actual inverse frame map with the original total-space topology. -/
theorem actualFrameInverseTotal_contMDiffOn :
    ContMDiffOn IF IF ∞
      (fun z : M × SU2Model =>
        (TotalSpace.mk' SU2Model z.1 (e.symmL ℂ z.1 z.2) : TotalSpace SU2Model B.Fiber))
      {z | z.1 ∈ e.baseSet} := by
  have h := (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).mono
    (fun z hz => e.mem_target.mpr hz)
  apply h.congr
  intro z hz
  rw [e.symmL_apply hz]
  exact e.mk_symm hz z.2

/-- The real quadratic field is supplied by B, not imposed on the desired projector. -/
theorem actualFrameQuadratic_contMDiffOn :
    ContMDiffOn IF 𝓘(ℝ) ∞
      (fun z : M × SU2Model => ‖e.symmL ℂ z.1 z.2‖ ^ 2)
      {z | z.1 ∈ e.baseSet} := by
  exact B.normSquare_smooth.comp_contMDiffOn
    (actualFrameInverseTotal_contMDiffOn B e)

/-- A concrete nowhere-zero smooth local section on the actual frame domain. -/
theorem actualFrameFirstVector_contMDiffOn :
    ContMDiffOn (𝓡 4) IF ∞
      (fun x : M =>
        (TotalSpace.mk' SU2Model x (actualFrameFirstVector B e x) : TotalSpace SU2Model B.Fiber))
      e.baseSet := by
  exact (actualFrameInverseTotal_contMDiffOn B e).comp
    (contMDiffOn_id.prodMk
      (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun _ : M => EuclideanSpace.basisFun (Fin 2) ℂ 0) e.baseSet))
    (fun x hx => hx)

/-- Actual joint Hermitian pairing with the first frame vector, from the four
norm-square terms of the complex polarization identity. -/
theorem actualFrameFirstInner_contMDiffOn :
    ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model =>
        inner ℂ (actualFrameFirstVector B e z.1) (e.symmL ℂ z.1 z.2))
      {z | z.1 ∈ e.baseSet} := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  let U : Set (M × SU2Model) := {z | z.1 ∈ e.baseSet}
  let b : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let Q : M × SU2Model → ℝ := fun z => ‖e.symmL ℂ z.1 z.2‖ ^ 2
  have hQ : ContMDiffOn IF 𝓘(ℝ) ∞ Q U := actualFrameQuadratic_contMDiffOn B e
  have hb : ContMDiffOn IF 𝓘(ℝ, SU2Model) ∞ (fun _ : M × SU2Model => b) U :=
    contMDiffOn_const
  have hI : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞ (fun _ : M × SU2Model => Complex.I) U :=
    contMDiffOn_const
  have hv : ContMDiffOn IF 𝓘(ℝ, SU2Model) ∞ (Prod.snd : M × SU2Model → SU2Model) U :=
    contMDiffOn_snd
  have hplus : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model => (Q (z.1, b + z.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (hb.add hv))
        (fun z hz => hz))
  have hminus : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model => (Q (z.1, b - z.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (hb.sub hv))
        (fun z hz => hz))
  have hIplus : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model => (Q (z.1, b + Complex.I • z.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk
        (hb.add (hI.smul hv)))
        (fun z hz => hz))
  have hIminus : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model => (Q (z.1, b - Complex.I • z.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk
        (hb.sub (hI.smul hv)))
        (fun z hz => hz))
  have h := ((hplus.sub hminus).add
    ((hIminus.sub hIplus).mul hI)).div₀
      (contMDiffOn_const : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
        (fun _ : M × SU2Model => (4 : ℂ)) U) (by intro z hz; norm_num)
  apply h.congr
  intro z hz
  change inner ℂ (e.symmL ℂ z.1 b) (e.symmL ℂ z.1 z.2) = _
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Q, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow,
    map_add, map_sub, map_smul, RCLike.I_to_complex] using
    (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (e.symmL ℂ z.1 b) (e.symmL ℂ z.1 z.2))

def actualFrameLineCoefficient (z : M × SU2Model) : ℂ :=
  inner ℂ (actualFrameFirstVector B e z.1) (e.symmL ℂ z.1 z.2) /
    ((‖actualFrameFirstVector B e z.1‖ ^ 2 : ℝ) : ℂ)

theorem actualFrameLineCoefficient_contMDiffOn :
    ContMDiffOn IF 𝓘(ℝ, ℂ) ∞ (actualFrameLineCoefficient B e)
      {z | z.1 ∈ e.baseSet} := by
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  let U : Set (M × SU2Model) := {z | z.1 ∈ e.baseSet}
  have hdenR : ContMDiffOn IF 𝓘(ℝ) ∞
      (fun z : M × SU2Model => ‖actualFrameFirstVector B e z.1‖ ^ 2) U :=
    (actualFrameQuadratic_contMDiffOn B e).comp
      (contMDiffOn_fst.prodMk
        (contMDiffOn_const : ContMDiffOn IF 𝓘(ℝ, SU2Model) ∞
          (fun _ : M × SU2Model => EuclideanSpace.basisFun (Fin 2) ℂ 0) U))
      (fun z hz => hz)
  have hden : ContMDiffOn IF 𝓘(ℝ, ℂ) ∞
      (fun z : M × SU2Model => ((‖actualFrameFirstVector B e z.1‖ ^ 2 : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn hdenR
  apply (actualFrameFirstInner_contMDiffOn B e).div₀ hden
  intro z hz
  exact Complex.ofReal_ne_zero.mpr
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (actualFrameFirstVector_ne_zero B e z.1 hz)))

theorem actualFrameLineProjection_coordinate (x : M) (v : SU2Model) :
    actualFrameLineProjection B e x (e.symmL ℂ x v) =
      e.symmL ℂ x (actualFrameLineCoefficient B e (x, v) •
        EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  rw [actualFrameLineProjection_apply, map_smul]
  rfl

/-- Joint smoothness of the actual projector evaluation on the ORIGINAL bundle.
This is not inferred from pointwise linearity. -/
theorem actualFrameLineProjection_contMDiffOn :
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model B.Fiber =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFrameLineProjection B e z.proj z.snd) : TotalSpace SU2Model B.Fiber))
      e.source := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  let U : Set (M × SU2Model) := {z | z.1 ∈ e.baseSet}
  have hmodel : ContMDiffOn IF IF ∞
      (fun z : M × SU2Model => (z.1, actualFrameLineCoefficient B e z •
        EuclideanSpace.basisFun (Fin 2) ℂ 0)) U :=
    contMDiffOn_fst.prodMk
      ((actualFrameLineCoefficient_contMDiffOn B e).smul
        (contMDiffOn_const : ContMDiffOn IF 𝓘(ℝ, SU2Model) ∞
          (fun _ : M × SU2Model => EuclideanSpace.basisFun (Fin 2) ℂ 0) U))
  have hinv := (actualFrameInverseTotal_contMDiffOn B e).comp hmodel
    (fun z hz => hz)
  have h := hinv.comp (e.contMDiffOn (IB := 𝓡 4) (n := ∞))
    (fun z hz => e.mem_target.mp (e.map_source hz))
  apply h.congr
  intro z hz
  have hx : z.proj ∈ e.baseSet := e.mem_source.mp hz
  have he : e z = (z.proj, (e z).2) := (e.mk_proj_snd hz).symm
  have hv : e.symmL ℂ z.proj (e z).2 = z.snd := by
    rw [e.symmL_apply hx, e.symm_proj_apply z hx]
  change TotalSpace.mk' SU2Model z.proj
      (actualFrameLineProjection B e z.proj z.snd) =
    TotalSpace.mk' SU2Model (e z).1 (e.symmL ℂ (e z).1
      (actualFrameLineCoefficient B e (e z) • EuclideanSpace.basisFun (Fin 2) ℂ 0))
  rw [he]
  rw [← actualFrameLineProjection_coordinate, hv]

def actualFrameDomain : TopologicalSpace.Opens M := ⟨e.baseSet, e.open_baseSet⟩

/-- The exact inclusion-pullback topology used in NormalReduction.smooth,
restricted here only to the genuine open frame domain. -/
theorem actualFrameLineProjection_pullback_contMDiff :
    let U := actualFrameDomain B e
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFrameLineProjection B e z.proj.val z.snd) :
            TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber))) := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  let U := actualFrameDomain B e
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : ContMDiffMap (𝓡 4) (𝓡 4) U M ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
  letI := VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := B.Fiber) inc
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model B.Fiber (𝓡 4) f
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hsource (z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)) :
      z ∈ ep.source := by
    apply ep.mem_source.mpr
    change z.proj.val ∈ e.baseSet
    exact z.proj.property
  have hbase : ContMDiff IF (𝓡 4) ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => z.proj.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).comp
      (contMDiff_proj (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
        (IB := 𝓡 4) (n := ∞))
  have hcoordinates : ContMDiff IF 𝓘(ℝ, SU2Model) ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => (ep z).2) :=
    ((ep.contMDiff_iff hsource).mp
      (contMDiff_id : ContMDiff IF IF ∞
        (id : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) →
          TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)))).2
  have hc := (actualFrameLineCoefficient_contMDiffOn B e).comp_contMDiff
    (hbase.prodMk hcoordinates) (fun z => z.proj.property)
  have hcoord := hc.smul
    (contMDiff_const : ContMDiff IF 𝓘(ℝ, SU2Model) ∞
      (fun _ : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        EuclideanSpace.basisFun (Fin 2) ℂ 0))
  apply (ep.contMDiff_iff
    (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => hsource
      (TotalSpace.mk' SU2Model (E := ((inc : U → M) *ᵖ B.Fiber)) z.proj
        (actualFrameLineProjection B e z.proj.val z.snd)))).mpr
  refine ⟨contMDiff_proj (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    (IB := 𝓡 4) (n := ∞), ?_⟩
  apply hcoord.congr
  intro z
  have hv : e.symmL ℂ z.proj.val (ep z).2 = z.snd := by
    change e.symmL ℂ z.proj.val (e ⟨z.proj.val, z.snd⟩).2 = z.snd
    rw [e.symmL_apply z.proj.property, e.symm_apply_apply_mk z.proj.property]
  change (e ⟨z.proj.val, actualFrameLineProjection B e z.proj.val z.snd⟩).2 =
    actualFrameLineCoefficient B e (z.proj.val, (ep z).2) •
      EuclideanSpace.basisFun (Fin 2) ℂ 0
  calc
    _ = (e ⟨z.proj.val, actualFrameLineProjection B e z.proj.val
        (e.symmL ℂ z.proj.val (ep z).2)⟩).2 := by rw [hv]
    _ = (e ⟨z.proj.val, e.symmL ℂ z.proj.val
        (actualFrameLineCoefficient B e (z.proj.val, (ep z).2) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)⟩).2 := by
      rw [actualFrameLineProjection_coordinate]
    _ = _ := by
      simpa only [e.symmL_apply z.proj.property] using
        congrArg Prod.snd (e.apply_mk_symm z.proj.property
          (actualFrameLineCoefficient B e (z.proj.val, (ep z).2) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0))

end LocalFrame

variable {K : Representative} {d : ImmersedDisk K}

/-- The projector in the given outer framing, for the actual arbitrary bundle. -/
def actualFramedOuterProjector (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : Ambient d) : E.AmbientFiber x →L[ℂ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualFrameLineProjection E.bundle E.outer x

/-- The projector in the given inner framing, for the actual arbitrary bundle. -/
def actualFramedInnerProjector (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : Ambient d) : E.AmbientFiber x →L[ℂ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualFrameLineProjection E.bundle E.inner x

/-- Both genuine open frame domains retain the entire prescribed ends. -/
theorem actualFramedEndProjector_domains (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    range (outerEnd d) ⊆ (actualFrameDomain E.bundle E.outer : Set (Ambient d)) ∧
      range (innerEndMap d) ⊆ (actualFrameDomain E.bundle E.inner : Set (Ambient d)) := by
  letI := G.ambientCharts
  exact ⟨E.outer_end, E.inner_end⟩

/-- Original outer end, with every original nonnegative time including zero. -/
theorem actualFramedOuterProjector_originalEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    actualFramedOuterProjector G E (outerEnd d p)
      (E.outer.symmL ℂ (outerEnd d p) v) =
        E.outer.symmL ℂ (outerEnd d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let b : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hd : ((‖E.outer.symmL ℂ (outerEnd d p) b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hi : inner ℂ (E.outer.symmL ℂ (outerEnd d p) b)
        (E.outer.symmL ℂ (outerEnd d p) b) = 1 :=
      (E.outer_unitary p b b).trans (by simp [b])
    have hc : ((‖E.outer.symmL ℂ (outerEnd d p) b‖ ^ 2 : ℝ) : ℂ) =
        (‖E.outer.symmL ℂ (outerEnd d p) b‖ : ℂ) ^ 2 :=
      Complex.ofReal_pow _ _
    exact hc.trans ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (E.outer.symmL ℂ (outerEnd d p) b)).symm.trans hi)
  change actualFrameLineProjection E.bundle E.outer (outerEnd d p)
    (E.outer.symmL ℂ (outerEnd d p) v) = _
  rw [actualFrameLineProjection_apply]
  change (inner ℂ (E.outer.symmL ℂ (outerEnd d p) b)
    (E.outer.symmL ℂ (outerEnd d p) v) /
      ((‖E.outer.symmL ℂ (outerEnd d p) b‖ ^ 2 : ℝ) : ℂ)) •
        E.outer.symmL ℂ (outerEnd d p) b = _
  rw [E.outer_unitary, hd, div_one, EuclideanSpace.basisFun_inner, map_smul]

/-- Original inner end, with the same first line, angles and all original times. -/
theorem actualFramedInnerProjector_originalEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    actualFramedInnerProjector G E (innerEndMap d p)
      (E.inner.symmL ℂ (innerEndMap d p) v) =
        E.inner.symmL ℂ (innerEndMap d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let b : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hd : ((‖E.inner.symmL ℂ (innerEndMap d p) b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hi : inner ℂ (E.inner.symmL ℂ (innerEndMap d p) b)
        (E.inner.symmL ℂ (innerEndMap d p) b) = 1 :=
      (E.inner_unitary p b b).trans (by simp [b])
    have hc : ((‖E.inner.symmL ℂ (innerEndMap d p) b‖ ^ 2 : ℝ) : ℂ) =
        (‖E.inner.symmL ℂ (innerEndMap d p) b‖ : ℂ) ^ 2 :=
      Complex.ofReal_pow _ _
    exact hc.trans ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (E.inner.symmL ℂ (innerEndMap d p) b)).symm.trans hi)
  change actualFrameLineProjection E.bundle E.inner (innerEndMap d p)
    (E.inner.symmL ℂ (innerEndMap d p) v) = _
  rw [actualFrameLineProjection_apply]
  change (inner ℂ (E.inner.symmL ℂ (innerEndMap d p) b)
    (E.inner.symmL ℂ (innerEndMap d p) v) /
      ((‖E.inner.symmL ℂ (innerEndMap d p) b‖ ^ 2 : ℝ) : ℂ)) •
        E.inner.symmL ℂ (innerEndMap d p) b = _
  rw [E.inner_unitary, hd, div_one, EuclideanSpace.basisFun_inner, map_smul]

/-- Both actual projectors satisfy all fiber equations on their genuine open
frame domains. The input is arbitrary E, not a chosen global splitting. -/
theorem actualFramedEndProjector_fiber_properties (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    (∀ x ∈ E.outer.baseSet,
      (∀ v, actualFramedOuterProjector G E x (actualFramedOuterProjector G E x v) =
        actualFramedOuterProjector G E x v) ∧
      (∀ v w, inner ℂ (actualFramedOuterProjector G E x v) w =
        inner ℂ v (actualFramedOuterProjector G E x w)) ∧
      Module.finrank ℂ (LinearMap.range (actualFramedOuterProjector G E x).toLinearMap) = 1) ∧
    (∀ x ∈ E.inner.baseSet,
      (∀ v, actualFramedInnerProjector G E x (actualFramedInnerProjector G E x v) =
        actualFramedInnerProjector G E x v) ∧
      (∀ v w, inner ℂ (actualFramedInnerProjector G E x v) w =
        inner ℂ v (actualFramedInnerProjector G E x w)) ∧
      Module.finrank ℂ (LinearMap.range (actualFramedInnerProjector G E x).toLinearMap) = 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  constructor
  · intro x hx
    exact ⟨actualFrameLineProjection_idempotent E.bundle E.outer x,
      actualFrameLineProjection_hermitian E.bundle E.outer x,
      actualFrameLineProjection_rank_one E.bundle E.outer x hx⟩
  · intro x hx
    exact ⟨actualFrameLineProjection_idempotent E.bundle E.inner x,
      actualFrameLineProjection_hermitian E.bundle E.inner x,
      actualFrameLineProjection_rank_one E.bundle E.inner x hx⟩

/-- Both total projector evaluation maps are jointly smooth on the actual
end-frame sources, with the original bundle topology and smooth structure. -/
theorem actualFramedEndProjector_joint_contMDiffOn (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.totalTopology
    letI : ∀ q, TopologicalSpace (E.bundle.Fiber q) := fun q => inferInstance
    letI := E.bundle.fiberBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.bundle.Fiber)
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model E.bundle.Fiber =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFramedOuterProjector G E z.proj z.snd) : TotalSpace SU2Model E.bundle.Fiber))
      E.outer.source ∧
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model E.bundle.Fiber =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFramedInnerProjector G E z.proj z.snd) : TotalSpace SU2Model E.bundle.Fiber))
      E.inner.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.bundle.Fiber q) := fun q => inferInstance
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.bundle.Fiber)
  exact ⟨actualFrameLineProjection_contMDiffOn E.bundle E.outer,
    actualFrameLineProjection_contMDiffOn E.bundle E.inner⟩

theorem actualFramedOuterProjector_pullback_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualFrameDomain E.bundle E.outer
    let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber) =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFramedOuterProjector G E z.proj.val z.snd) :
            TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualFrameLineProjection_pullback_contMDiff E.bundle E.outer

theorem actualFramedInnerProjector_pullback_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := actualFrameDomain E.bundle E.inner
    let inc : C(U, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → Ambient d) *ᵖ E.AmbientFiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber) =>
        (TotalSpace.mk' SU2Model z.proj
          (actualFramedInnerProjector G E z.proj.val z.snd) :
            TotalSpace SU2Model ((inc : U → Ambient d) *ᵖ E.AmbientFiber))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualFrameLineProjection_pullback_contMDiff E.bundle E.inner

end KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
end

end

/- Exact frozen non-import body 2. -/
section

/-!
Actual one-patch removal of zeros of an ambient rank-two section along a
two-dimensional smooth surface. The perturbation is made in the original
ambient bundle, using one genuine local frame and a scalar bump. A constant
outside the actual two-dimensional bad image is chosen by Hausdorff dimension.
No bundle trivialization over the whole surface, transport, global nonzero
section, or completed reduction is assumed.

Active, unexecuted source. The local primitives below are construction inputs;
the later finite-cover construction must supply them from the original G/E.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualSurfacePatchBadDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualSurfacePatchBadCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualSurfacePatchBadCoordinates_contDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualSurfacePatchBadCoordinates_image_dimH_le_two,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualSurfacePatch_good_constants_dense,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualFrameConstantPatch,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualFrameConstantPatch_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualFrameConstantPatch_eq_of_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.actualFrameConstantPatch_nonzero_of_not_bad,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.exists_actualSurfaceFramePatch,
    `KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation.exists_actualFiniteSurfaceFramePatches
  ] do
    if env.contains name then
      throwError "Actual relative section declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section Patch

variable {S A : Type} [TopologicalSpace S] [ChartedSpace (Model 2) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace A] [ChartedSpace (Model 4) A] [IsManifold (𝓡 4) ∞ A]
variable (B : NativeSU2Bundle.{u} A)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → A))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable (f : S → A) (s : ∀ x : A, B.Fiber x) (b : A → ℝ) (p : S)

def actualSurfacePatchBadDomain : Set (Model 2) :=
  {z | z ∈ (extChartAt (𝓡 2) p).target ∧
    b (f ((extChartAt (𝓡 2) p).symm z)) ≠ 0 ∧
    f ((extChartAt (𝓡 2) p).symm z) ∈ e.baseSet}

def actualSurfacePatchBadCoordinates (z : Model 2) : SU2Model :=
  let x := f ((extChartAt (𝓡 2) p).symm z);
  -((b x)⁻¹ • (e (TotalSpace.mk' SU2Model x (s x))).2)

theorem actualSurfacePatchBadCoordinates_contDiffOn
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b) :
    ContDiffOn ℝ ∞ (actualSurfacePatchBadCoordinates B e f s b p)
      (actualSurfacePatchBadDomain B e f b p) := by
  let U := actualSurfacePatchBadDomain B e f b p
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (extChartAt (𝓡 2) p).symm U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 2) p).mono (fun z hz => hz.1)
  have hx := hf.comp_contMDiffOn hc
  have hsx := hs.comp_contMDiffOn hx
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞)).comp hsx
    (fun z hz => e.mem_source.mpr hz.2.2)
  have hcoord : ContMDiffOn (𝓡 2) 𝓘(ℝ, SU2Model) ∞
      (fun z => (e (TotalSpace.mk' SU2Model
        (f ((extChartAt (𝓡 2) p).symm z))
        (s (f ((extChartAt (𝓡 2) p).symm z))))).2) U :=
    contMDiff_snd.comp_contMDiffOn he
  have hscalar := (hb.comp_contMDiffOn hx).inv₀ (fun z hz => hz.2.1)
  exact (hscalar.smul hcoord).neg.contDiffOn

theorem actualSurfacePatchBadCoordinates_image_dimH_le_two
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b) :
    dimH (actualSurfacePatchBadCoordinates B e f s b p ''
      actualSurfacePatchBadDomain B e f b p) ≤ (2 : ℝ≥0∞) := by
  have hd := (actualSurfacePatchBadCoordinates_contDiffOn B e f s b p hf hs hb).differentiableOn
    (by simp)
  calc
    dimH (actualSurfacePatchBadCoordinates B e f s b p ''
        actualSurfacePatchBadDomain B e f b p) ≤
        dimH (actualSurfacePatchBadDomain B e f b p) := hd.dimH_image_le
    _ ≤ dimH (Set.univ : Set (Model 2)) := dimH_mono (subset_univ _)
    _ = 2 := by
      rw [Real.dimH_univ_eq_finrank]
      simp only [Model, finrank_euclideanSpace_fin, Nat.cast_ofNat]

theorem actualSurfacePatch_good_constants_dense
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b) :
    Dense (actualSurfacePatchBadCoordinates B e f s b p ''
      actualSurfacePatchBadDomain B e f b p)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  apply (actualSurfacePatchBadCoordinates_image_dimH_le_two B e f s b p hf hs hb).trans_lt
  have hdim : Module.finrank ℝ SU2Model = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ SU2Model,
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [hdim]
  norm_num

def actualFrameConstantPatch (c : SU2Model) (x : A) : B.Fiber x :=
  s x + b x • e.symmL ℂ x c

theorem actualFrameConstantPatch_contMDiff
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b)
    (hsupp : tsupport b ⊆ e.baseSet) (c : SU2Model) :
    ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (actualFrameConstantPatch B e s b c x) :
        TotalSpace SU2Model B.Fiber)) := by
  have hframe : ContMDiffOn (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (e.symmL ℂ x c) :
        TotalSpace SU2Model B.Fiber)) e.baseSet :=
    (actualFrameInverseTotal_contMDiffOn B e).comp
      (contMDiffOn_id.prodMk
        (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
          (fun _ : A => c) e.baseSet)) (fun x hx => hx)
  exact hs.add_section
    (ContMDiffOn.smul_section_of_tsupport hb.contMDiffOn
      e.open_baseSet hsupp hframe)

theorem actualFrameConstantPatch_eq_of_zero (c : SU2Model) (x : A) (hb : b x = 0) :
    actualFrameConstantPatch B e s b c x = s x := by
  simp only [actualFrameConstantPatch, hb, zero_smul, add_zero]

theorem actualFrameConstantPatch_nonzero_of_not_bad
    (hsupp : tsupport b ⊆ e.baseSet)
    (hchart : ∀ q : S, b (f q) ≠ 0 → q ∈ (extChartAt (𝓡 2) p).source)
    (c : SU2Model)
    (hc : c ∉ actualSurfacePatchBadCoordinates B e f s b p ''
      actualSurfacePatchBadDomain B e f b p)
    (q : S) (hbq : b (f q) ≠ 0) :
    actualFrameConstantPatch B e s b c (f q) ≠ 0 := by
  intro hz
  have hqchart := hchart q hbq
  have hbase : f q ∈ e.baseSet := hsupp (subset_closure hbq)
  have he := congrArg (e.continuousLinearMapAt ℂ (f q)) hz
  rw [map_zero] at he
  change (e.continuousLinearMapAt ℂ (f q))
    (s (f q) + b (f q) • e.symmL ℂ (f q) c) = 0 at he
  have he' : (e (TotalSpace.mk' SU2Model (f q) (s (f q)))).2 + b (f q) • c = 0 := by
    rw [map_add, ContinuousLinearMap.map_smul_of_tower,
      e.continuousLinearMapAt_symmL (R := ℂ) hbase,
      e.continuousLinearMapAt_apply_of_mem (R := ℂ) hbase] at he
    exact he
  have hbc : b (f q) • c = -(e (TotalSpace.mk' SU2Model (f q) (s (f q)))).2 :=
    eq_neg_of_add_eq_zero_right he'
  have hvalue : c = -((b (f q))⁻¹ • (e (TotalSpace.mk' SU2Model (f q) (s (f q)))).2) := by
    calc
      c = (b (f q))⁻¹ • (b (f q) • c) := (inv_smul_smul₀ hbq c).symm
      _ = -((b (f q))⁻¹ • (e (TotalSpace.mk' SU2Model (f q) (s (f q)))).2) := by
        rw [hbc, smul_neg]
  apply hc
  refine ⟨extChartAt (𝓡 2) p q, ?_, ?_⟩
  · exact ⟨(extChartAt (𝓡 2) p).map_source hqchart,
      by simpa only [(extChartAt (𝓡 2) p).left_inv hqchart] using hbq,
      by simpa only [(extChartAt (𝓡 2) p).left_inv hqchart] using hbase⟩
  · exact (congrArg
      (fun r : S => -((b (f r))⁻¹ •
        (e (TotalSpace.mk' SU2Model (f r) (s (f r)))).2))
      ((extChartAt (𝓡 2) p).left_inv hqchart)).trans hvalue.symm

/-- A single genuine frame bump removes all zeros on its nonzero set and
preserves every previously nonzero surface point, including outside the patch.
The constant is selected from the dense complement of an actual smooth image. -/
theorem exists_actualSurfaceFramePatch
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b)
    (hsupp : tsupport b ⊆ e.baseSet)
    (hchart : ∀ q : S, b (f q) ≠ 0 → q ∈ (extChartAt (𝓡 2) p).source) :
    ∃ c : SU2Model,
      ContMDiff (𝓡 4) IF ∞
        (fun x => (TotalSpace.mk' SU2Model x (actualFrameConstantPatch B e s b c x) :
          TotalSpace SU2Model B.Fiber)) ∧
      (∀ x : A, b x = 0 → actualFrameConstantPatch B e s b c x = s x) ∧
      ∀ q : S, s (f q) ≠ 0 ∨ b (f q) ≠ 0 →
        actualFrameConstantPatch B e s b c (f q) ≠ 0 := by
  obtain ⟨c, hc⟩ := (actualSurfacePatch_good_constants_dense B e f s b p hf hs hb).nonempty
  refine ⟨c, actualFrameConstantPatch_contMDiff B e s b hs hb hsupp c,
    actualFrameConstantPatch_eq_of_zero B e s b c, ?_⟩
  intro q hq
  by_cases hbq : b (f q) = 0
  · rw [actualFrameConstantPatch_eq_of_zero B e s b c (f q) hbq]
    exact hq.resolve_right (not_not_intro hbq)
  · exact actualFrameConstantPatch_nonzero_of_not_bad B e f s b p hsupp hchart c hc q hbq

/-- Finite iteration uses the actual one-patch construction. Later patches
cannot create a zero at an already nonzero surface point: where the new bump
is nonzero its own avoidance theorem applies, and elsewhere the section is
literally unchanged. No smallness, generic transversality, or bundle transport
is supplied as a premise. -/
theorem exists_actualFiniteSurfaceFramePatches
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hs : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model B.Fiber)))
    {ι : Type} (es : ι → Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → A))
    [∀ i, (es i).IsLinear ℂ] [∀ i, MemTrivializationAtlas (es i)]
    (bs : ι → A → ℝ) (ps : ι → S)
    (hb : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (bs i))
    (hsupp : ∀ i, tsupport (bs i) ⊆ (es i).baseSet)
    (hchart : ∀ i (q : S), bs i (f q) ≠ 0 →
      q ∈ (extChartAt (𝓡 2) (ps i)).source)
    (D : Set A) (hD : ∀ i, ∀ x ∈ D, bs i x = 0) (t : Finset ι) :
    ∃ s' : ∀ x : A, B.Fiber x,
      ContMDiff (𝓡 4) IF ∞
        (fun x => (TotalSpace.mk' SU2Model x (s' x) : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧
      ∀ q : S, s (f q) ≠ 0 ∨ (∃ i ∈ t, bs i (f q) ≠ 0) → s' (f q) ≠ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      refine ⟨s, hs, fun x hx => rfl, ?_⟩
      intro q hq
      simpa only [Finset.notMem_empty, false_and, exists_false, or_false] using hq
  | @insert i t hi ih =>
      obtain ⟨u, hu, huD, hunz⟩ := ih
      obtain ⟨c, hc, hcD, hcnz⟩ := exists_actualSurfaceFramePatch B (es i) f u (bs i) (ps i)
        hf hu (hb i) (hsupp i) (hchart i)
      refine ⟨actualFrameConstantPatch B (es i) u (bs i) c, hc, ?_, ?_⟩
      · intro x hx
        exact (hcD x (hD i x hx)).trans (huD x hx)
      · intro q hq
        apply hcnz q
        rcases hq with hq | ⟨j, hj, hbj⟩
        · exact Or.inl (hunz q (Or.inl hq))
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr hbj
          · exact Or.inl (hunz q (Or.inr ⟨j, hj, hbj⟩))

end Patch

end KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation

end
end

/- Exact frozen non-import body 3. -/
section

/-!
Actual relative ambient section of arbitrary original E, nonzero along the
whole original completed surface. The two prescribed first frame vectors are
retained on the ENTIRE original ambient ends, including time zero.

The initial section is constructed using actual closed-end cutoffs. Its zero
set on the surface is a closed subset of the original compact middle. The
original smooth embedding supplies finitely many ambient frame bumps whose
surface restrictions lie in one actual two-dimensional chart. The preceding
proved image-avoidance construction removes those zeros one patch at a time.

No global frame, transport, smooth cylindrical parametrization, or nowhere-zero
section is an input. A normal reduction and its neighborhood/support coupling
are later constructions; they are not asserted in this active unexecuted file.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualCompactNormalDisk

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.exists_actualAmbientSection_originalEnds,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.exists_actualRelativeSurfaceFrameBump,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.exists_actualRelativeAmbientSection,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.exists_actualRelativeAmbientSection_originalEnds,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection_smooth,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection_surface_nonzero,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection.actualRelativeAmbientSection_originalClosedEnd_nonzero
  ] do
    if env.contains name then
      throwError "Actual relative section declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

/-- The initial section is already exact on both whole original ambient ends.
Its possible zeros in the middle are allowed at this construction stage. -/
theorem exists_actualAmbientSection_originalEnds (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : ∀ x : Ambient d, E.AmbientFiber x,
      ASDReference.SmoothAmbientSection E s ∧
      (∀ x ∈ originalClosedEnd d true, s x = actualFrameFirstVector E.bundle E.outer x) ∧
      ∀ x ∈ originalClosedEnd d false, s x = actualFrameFirstVector E.bundle E.inner x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  have houter : originalClosedEnd d true ⊆ E.outer.baseSet := by
    rw [originalClosedEnd_eq_range]
    rintro x ⟨p, rfl⟩
    exact E.outer_end ⟨p, rfl⟩
  have hinner : originalClosedEnd d false ⊆ E.inner.baseSet := by
    rw [originalClosedEnd_eq_range]
    rintro x ⟨p, rfl⟩
    exact E.inner_end ⟨p, rfl⟩
  have hcut (side : Bool) (U : Set (Ambient d)) (hU : IsOpen U)
      (hCU : originalClosedEnd d side ⊆ U) :
      ∃ b : Ambient d → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b ∧ tsupport b ⊆ U ∧
        ∀ x ∈ originalClosedEnd d side, b x = 1 := by
    have hd : Disjoint Uᶜ (originalClosedEnd d side) :=
      Set.disjoint_left.mpr (fun x hx hc => hx (hCU hc))
    obtain ⟨b, hbzero, hbone, hb⟩ :=
      exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
        hU.isClosed_compl (originalClosedEnd_isClosed d side) hd (n := (⊤ : ℕ∞))
    refine ⟨b, b.contMDiff, ?_, ?_⟩
    · intro x hx
      by_contra hout
      have he : (b : Ambient d → ℝ) =ᶠ[𝓝 x] (0 : Ambient d → ℝ) :=
        hbzero.filter_mono (nhds_le_nhdsSet hout)
      exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
    · intro x hx
      exact hbone.self_of_nhdsSet x hx
  obtain ⟨bo, hbo, hbosupp, hboone⟩ := hcut true
    (E.outer.baseSet ∩ (originalSeamOpen G true : Set (Ambient d)))
    (E.outer.open_baseSet.inter (originalSeamOpen G true).isOpen)
    (fun x hx => ⟨houter hx, originalClosedEnd_subset_seam G true hx⟩)
  obtain ⟨bi, hbi, hbisupp, hbione⟩ := hcut false
    (E.inner.baseSet ∩ (originalSeamOpen G false : Set (Ambient d)))
    (E.inner.open_baseSet.inter (originalSeamOpen G false).isOpen)
    (fun x hx => ⟨hinner hx, originalClosedEnd_subset_seam G false hx⟩)
  have hbionouter (x : Ambient d) (hx : x ∈ originalClosedEnd d true) : bi x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
      (originalClosedEnd_subset_seam G true hx) (hbisupp h).2
  have hbooninner (x : Ambient d) (hx : x ∈ originalClosedEnd d false) : bo x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
      (hbosupp h).2 (originalClosedEnd_subset_seam G false hx)
  let so : ∀ x : Ambient d, E.AmbientFiber x :=
    fun x => bo x • actualFrameFirstVector E.bundle E.outer x
  let si : ∀ x : Ambient d, E.AmbientFiber x :=
    fun x => bi x • actualFrameFirstVector E.bundle E.inner x
  have hso : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (so x) : TotalSpace SU2Model E.AmbientFiber)) :=
    ContMDiffOn.smul_section_of_tsupport hbo.contMDiffOn E.outer.open_baseSet
      (fun x hx => (hbosupp hx).1) (actualFrameFirstVector_contMDiffOn E.bundle E.outer)
  have hsi : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (si x) : TotalSpace SU2Model E.AmbientFiber)) :=
    ContMDiffOn.smul_section_of_tsupport hbi.contMDiffOn E.inner.open_baseSet
      (fun x hx => (hbisupp hx).1) (actualFrameFirstVector_contMDiffOn E.bundle E.inner)
  refine ⟨fun x => si x + so x, hsi.add_section hso, ?_, ?_⟩
  · intro x hx
    simp only [si, so, hbionouter x hx, hboone x hx, zero_smul, one_smul, zero_add]
  · intro x hx
    simp only [si, so, hbione x hx, hbooninner x hx, one_smul, zero_smul, add_zero]

/-- A literal ambient frame bump at any surface point away from the two
closed original ambient ends. The chart containment comes from the ORIGINAL
smooth embedding and does not choose a new surface or base point. -/
theorem exists_actualRelativeSurfaceFrameBump (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : Surface d)
    (hp : surfaceMap d p ∉ originalClosedEnd d true ∪ originalClosedEnd d false) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ b : Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ b ∧ b (surfaceMap d p) = 1 ∧
      tsupport b ⊆ (trivializationAt SU2Model E.bundle.Fiber (surfaceMap d p)).baseSet ∧
      (∀ x ∈ originalClosedEnd d true ∪ originalClosedEnd d false, b x = 0) ∧
      ∀ q : Surface d, b (surfaceMap d q) ≠ 0 →
        q ∈ (extChartAt (𝓡 2) p).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let e := trivializationAt SU2Model E.bundle.Fiber (surfaceMap d p)
  let D := originalClosedEnd d true ∪ originalClosedEnd d false
  have hD : IsClosed D := (originalClosedEnd_isClosed d true).union
    (originalClosedEnd_isClosed d false)
  obtain ⟨V, hV, hVpre⟩ := G.surfaceEmbedding.isEmbedding.isInducing.isOpen_iff.mp
    (isOpen_extChartAt_source (I := 𝓡 2) p)
  have hVp : surfaceMap d p ∈ V := by
    change p ∈ surfaceMap d ⁻¹' V
    rw [hVpre]
    exact mem_extChartAt_source (I := 𝓡 2) p
  let U : Set (Ambient d) := (e.baseSet ∩ V) ∩ Dᶜ
  have hU : IsOpen U := (e.open_baseSet.inter hV).inter hD.isOpen_compl
  have hpU : surfaceMap d p ∈ U :=
    ⟨⟨FiberBundle.mem_baseSet_trivializationAt SU2Model E.bundle.Fiber (surfaceMap d p), hVp⟩, hp⟩
  have hdis : Disjoint Uᶜ ({surfaceMap d p} : Set (Ambient d)) := by
    apply Set.disjoint_left.mpr
    rintro x hx rfl
    exact hx hpU
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hdis (n := (⊤ : ℕ∞))
  have hsupp : tsupport (b : Ambient d → ℝ) ⊆ U := by
    intro x hx
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 x] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  refine ⟨b, b.contMDiff, hbone.self_of_nhdsSet _ (mem_singleton _),
    fun x hx => (hsupp hx).1.1, ?_, ?_⟩
  · intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact (hsupp hs).2 hx
  · intro q hq
    have hqV : surfaceMap d q ∈ V := (hsupp (subset_closure hq)).1.2
    change q ∈ surfaceMap d ⁻¹' V at hqV
    rwa [hVpre] at hqV

/-- The actual whole ambient section, smooth on the ORIGINAL bundle, nonzero
on the ENTIRE original surface, and unchanged on both full original ends.
All local suppliers are constructed above from G/E; no nonzero-section or
relative-extension conclusion is a premise. -/
theorem exists_actualRelativeAmbientSection (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : ∀ x : Ambient d, E.AmbientFiber x,
      ASDReference.SmoothAmbientSection E s ∧
      (∀ p : Surface d, s (surfaceMap d p) ≠ 0) ∧
      (∀ x ∈ originalClosedEnd d true, s x = actualFrameFirstVector E.bundle E.outer x) ∧
      ∀ x ∈ originalClosedEnd d false, s x = actualFrameFirstVector E.bundle E.inner x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.ambientT2
  letI := G.surfaceT2
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  obtain ⟨s0, hs0, hso, hsi⟩ := exists_actualAmbientSection_originalEnds G E
  have hs0' : ContMDiff (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (s0 x) : TotalSpace SU2Model E.AmbientFiber)) := hs0
  let D : Set (Ambient d) := originalClosedEnd d true ∪ originalClosedEnd d false
  have hnzD : ∀ x ∈ D, s0 x ≠ 0 := by
    intro x hx
    rcases hx with hx | hx
    · rw [hso x hx]
      apply actualFrameFirstVector_ne_zero E.bundle E.outer x
      rw [originalClosedEnd_eq_range] at hx
      rcases hx with ⟨p, rfl⟩
      exact E.outer_end ⟨p, rfl⟩
    · rw [hsi x hx]
      apply actualFrameFirstVector_ne_zero E.bundle E.inner x
      rw [originalClosedEnd_eq_range] at hx
      rcases hx with ⟨p, rfl⟩
      exact E.inner_end ⟨p, rfl⟩
  let Z : Set (Surface d) := {p | s0 (surfaceMap d p) = 0}
  have hquad : Continuous (fun p : Surface d => ‖s0 (surfaceMap d p)‖ ^ 2) :=
    (E.bundle.normSquare_smooth.comp (hs0'.comp G.surfaceEmbedding.contMDiff)).continuous
  have hZ : IsClosed Z := by
    have heq : Z = (fun p : Surface d => ‖s0 (surfaceMap d p)‖ ^ 2) ⁻¹' {0} := by
      ext p
      simp only [Z, mem_setOf_eq, mem_preimage, mem_singleton_iff, pow_eq_zero_iff
        (by decide : (2 : ℕ) ≠ 0), norm_eq_zero]
    rw [heq]
    exact isClosed_singleton.preimage hquad
  have hZcore : Z ⊆ actualSurfaceCoreSet d := by
    intro p hp
    rcases actualSurface_core_or_originalEnd d p with hc | ⟨side, c, t, rfl⟩
    · exact hc
    · exfalso
      apply hnzD (surfaceMap d (originalEndSurfacePoint d side c t)) ?_ hp
      have he : surfaceMap d (originalEndSurfacePoint d side c t) ∈ originalClosedEnd d side := by
        rw [originalEndSurfacePoint_surfaceMap, originalClosedEnd_eq_range]
        exact ⟨(ASDGeometry.endKnot (K := K) side c, t), rfl⟩
      cases side
      · exact Or.inr he
      · exact Or.inl he
  have hZcompact : IsCompact Z := (actualSurfaceCoreSet_isCompact d).of_isClosed_subset hZ hZcore
  have hpatch (p : Z) := exists_actualRelativeSurfaceFrameBump G E p.val
    (fun hp => hnzD (surfaceMap d p.val) hp p.property)
  choose b hb hbone hbsupp hbD hbchart using hpatch
  let U (p : Z) : Set (Surface d) := {q | b p (surfaceMap d q) ≠ 0}
  have hU (p : Z) : IsOpen (U p) :=
    isOpen_ne_fun ((hb p).continuous.comp G.surfaceEmbedding.contMDiff.continuous) continuous_const
  have hcover : Z ⊆ ⋃ p : Z, U p := by
    intro q hq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    change b ⟨q, hq⟩ (surfaceMap d q) ≠ 0
    rw [hbone]
    exact one_ne_zero
  obtain ⟨t, ht⟩ := hZcompact.elim_finite_subcover U hU hcover
  let es (p : Z) := trivializationAt SU2Model E.bundle.Fiber (surfaceMap d p.val)
  letI : ∀ p : Z, (es p).IsLinear ℂ := fun p => inferInstance
  letI : ∀ p : Z, MemTrivializationAtlas (es p) := fun p => inferInstance
  obtain ⟨s, hs, hsD, hsnz⟩ := exists_actualFiniteSurfaceFramePatches E.bundle
    (surfaceMap d) s0 G.surfaceEmbedding.contMDiff hs0' es b (fun p : Z => p.val)
    hb hbsupp hbchart D hbD t
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · intro p
    apply hsnz p
    by_cases hp : s0 (surfaceMap d p) = 0
    · right
      have hpU := ht hp
      rcases mem_iUnion.mp hpU with ⟨i, hi⟩
      rcases mem_iUnion.mp hi with ⟨hit, hip⟩
      exact ⟨i, hit, show b i (surfaceMap d p) ≠ 0 from hip⟩
    · exact Or.inl hp
  · intro x hx
    exact (hsD x (Or.inl hx)).trans (hso x hx)
  · intro x hx
    exact (hsD x (Or.inr hx)).trans (hsi x hx)

/-- Literal endpoint statement for all original UnitS3 points and every
nonnegative time, including zero. The angular parametrizations are unchanged. -/
theorem exists_actualRelativeAmbientSection_originalEnds (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : ∀ x : Ambient d, E.AmbientFiber x,
      ASDReference.SmoothAmbientSection E s ∧
      (∀ p : Surface d, s (surfaceMap d p) ≠ 0) ∧
      (∀ p : UnitS3 × EndTime, s (outerEnd d p) =
        E.outer.symmL ℂ (outerEnd d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
      ∀ p : UnitS3 × EndTime, s (innerEndMap d p) =
        E.inner.symmL ℂ (innerEndMap d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨s, hs, hnz, ho, hi⟩ := exists_actualRelativeAmbientSection G E
  refine ⟨s, hs, hnz, ?_, ?_⟩
  · intro p
    apply ho
    rw [originalClosedEnd_eq_range]
    exact ⟨p, rfl⟩
  · intro p
    apply hi
    rw [originalClosedEnd_eq_range]
    exact ⟨p, rfl⟩

/-- The actual chosen relative ambient section. Its existence was constructed
above for the original G and arbitrary E; it is not supplied as extra data. -/
def actualRelativeAmbientSection (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    (x : Ambient d) → E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (exists_actualRelativeAmbientSection G E).choose

theorem actualRelativeAmbientSection_smooth (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    ASDReference.SmoothAmbientSection E (actualRelativeAmbientSection G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (exists_actualRelativeAmbientSection G E).choose_spec.1

theorem actualRelativeAmbientSection_surface_nonzero (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : Surface d) :
    actualRelativeAmbientSection G E (surfaceMap d p) ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (exists_actualRelativeAmbientSection G E).choose_spec.2.1 p

theorem actualRelativeAmbientSection_outerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) :
    letI := G.ambientCharts
    actualRelativeAmbientSection G E (outerEnd d p) =
      E.outer.symmL ℂ (outerEnd d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (exists_actualRelativeAmbientSection G E).choose_spec.2.2.1
  rw [originalClosedEnd_eq_range]
  exact ⟨p, rfl⟩

theorem actualRelativeAmbientSection_innerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) :
    letI := G.ambientCharts
    actualRelativeAmbientSection G E (innerEndMap d p) =
      E.inner.symmL ℂ (innerEndMap d p) (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (exists_actualRelativeAmbientSection G E).choose_spec.2.2.2
  rw [originalClosedEnd_eq_range]
  exact ⟨p, rfl⟩

theorem actualRelativeAmbientSection_originalClosedEnd_nonzero (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (side : Bool) (x : Ambient d)
    (hx : x ∈ originalClosedEnd d side) :
    actualRelativeAmbientSection G E x ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [originalClosedEnd_eq_range] at hx
  rcases hx with ⟨p, rfl⟩
  cases side
  · change actualRelativeAmbientSection G E (innerEndMap d p) ≠ 0
    rw [actualRelativeAmbientSection_innerEnd]
    exact actualFrameFirstVector_ne_zero E.bundle E.inner (innerEndMap d p)
      (E.inner_end ⟨p, rfl⟩)
  · change actualRelativeAmbientSection G E (outerEnd d p) ≠ 0
    rw [actualRelativeAmbientSection_outerEnd]
    exact actualFrameFirstVector_ne_zero E.bundle E.outer (outerEnd d p)
      (E.outer_end ⟨p, rfl⟩)

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection

end
end

end

/- Exact frozen non-import body 2. -/
section

/-!
A new E-dependent support radius for the SAME original G, Q, F_L and normal
charts. The actual chosen ambient section is imported from its explicit
relative construction. It is not an assumed desired projector or reduction.

The compact-middle argument uses the already proved compact disk image and
the positive minimum of the SAME normal radius on its closed bad subset.
The two entire original ambient ends use the actual nonvanishing section.
No normal frame cover, compactification or properness theorem is reproved.

The old G-only radius, cutoff and angular form remain unchanged. This file
only constructs a smaller support neighborhood for the actual section.
The imported ambient-section construction is a frozen, unexecuted candidate
when this continuation is written; no validation or completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeNormalRadius
open NativeActualCompactNormalDisk NativeActualUniformNormalSupport
open NativeActualStrongInnerEndAmbientNeighborhood NativeActualFinalConeMetricData
open NativeActualCutoffAngularForm NativeActualRelativeAmbientSection

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormSquared,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormSquared_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNonzeroDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNonzeroDomain_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNonzeroDomain_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNonzeroDomain_originalClosedEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualClosedDiskImage_mono,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualClosedDiskImage_subset_target,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualClosedDiskImage_radius_le,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualClosedDiskImage_subset_larger_open,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.exists_actualCoreDiskInsideOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.exists_actualUniformDiskInsideOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.exists_actualSectionUniformRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionUniformNormalRadius,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionUniformNormalRadius_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_closure_subset,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_subset_nonzero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_subset_old,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_closure_subset_finalCharts,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport.actualSectionNormalNeighborhood_originalEnd
  ] do
    if env.contains name then
      throwError "Actual section normal-support declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The original physical norm-square of the actual relative section. -/
def actualSectionNormSquared (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : Ambient d) : ℝ :=
  ‖actualRelativeAmbientSection G E x‖ ^ 2

theorem actualSectionNormSquared_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actualSectionNormSquared G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  have hs := actualRelativeAmbientSection_smooth G E
  change ContMDiff (𝓡 4) IF ∞
    (fun x : Ambient d =>
      (TotalSpace.mk' SU2Model x (actualRelativeAmbientSection G E x) :
        TotalSpace SU2Model E.AmbientFiber)) at hs
  exact E.bundle.normSquare_smooth.comp hs

/-- Actual open nonzero locus, with no selected trivialization or altered norm. -/
def actualSectionNonzeroDomain (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    TopologicalSpace.Opens (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine ⟨{x | actualRelativeAmbientSection G E x ≠ 0}, ?_⟩
  have h := (actualSectionNormSquared_contMDiff G E).continuous
  have he : {x : Ambient d | actualRelativeAmbientSection G E x ≠ 0} =
      {x | actualSectionNormSquared G E x ≠ 0} := by
    ext x
    simp only [mem_setOf_eq, actualSectionNormSquared, ne_eq, sq_eq_zero_iff, norm_eq_zero]
  rw [he]
  exact isOpen_ne_fun h continuous_const

theorem actualSectionNonzeroDomain_mem (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : Ambient d) :
    x ∈ actualSectionNonzeroDomain G E ↔ actualRelativeAmbientSection G E x ≠ 0 := Iff.rfl

theorem actualSectionNonzeroDomain_surface (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    range (surfaceMap d) ⊆ (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  rintro x ⟨p, rfl⟩
  exact actualRelativeAmbientSection_surface_nonzero G E p

theorem actualSectionNonzeroDomain_originalClosedEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (side : Bool) :
    originalClosedEnd d side ⊆ (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  intro x hx
  exact actualRelativeAmbientSection_originalClosedEnd_nonzero G E side x hx

/-- A monotonicity consequence of the already fixed literal closed disk image. -/
theorem actualClosedDiskImage_mono (G : Geometry d) (r s : ℝ) (hrs : r ≤ s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualNormalClosedDiskImage G r ⊆ actualNormalClosedDiskImage G s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  rintro x ⟨q, hq, rfl⟩
  exact ⟨q, hq.trans hrs, rfl⟩

theorem actualClosedDiskImage_subset_target (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → actualNormalClosedDiskImage G r ⊆
      (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr x hx
  rcases hx with ⟨q, hq, rfl⟩
  exact (actualRelativeNormalHomeomorph G).map_source
    (actualNormalClosedDisk_subset_strongNormalCore G r hr hq).1

theorem actualClosedDiskImage_radius_le (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → ∀ x ∈ actualNormalClosedDiskImage G r,
      actualAmbientNormalRadius G x ≤ r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr x hx
  rcases hx with ⟨q, hq, rfl⟩
  rw [actualAmbientNormalRadius_realization G q
    (actualNormalClosedDisk_subset_strongNormalCore G r hr hq).1]
  exact hq

theorem actualClosedDiskImage_subset_larger_open (G : Geometry d) (r s : ℝ) (hrs : r < s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → actualNormalClosedDiskImage G r ⊆
      actualNormalOpenDiskImage G s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr x hx
  exact ⟨actualClosedDiskImage_subset_target G r hr hx,
    (actualClosedDiskImage_radius_le G r hr x hx).trans_lt hrs⟩

/-- A bounded auxiliary geometric statement. Its open set is concretely
instantiated below by the constructed nonzero locus, not left as a completion
hypothesis. Compactness is consumed from the genuine compact-middle disk. -/
theorem exists_actualCoreDiskInsideOpen (G : Geometry d)
    (U : TopologicalSpace.Opens (Ambient d)) (hU : range (surfaceMap d) ⊆ (U : Set (Ambient d))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ r : ℝ, 0 < r ∧ r ≤ actualUniformNormalRadius G / 2 ∧
      actualCoreNormalClosedDiskImage G r ⊆ (U : Set (Ambient d)) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let ρ := actualUniformNormalRadius G
  have hρ : 0 < ρ := (actualUniformNormalRadius_properties G).1
  let C := actualCoreNormalClosedDiskImage G ρ
  let A := C \ (U : Set (Ambient d))
  have hC : IsCompact C := actualCoreNormalClosedDiskImage_isCompact G ρ le_rfl
  have hA : IsCompact A := hC.diff U.isOpen
  have htarget : C ⊆ (actualRelativeNormalHomeomorph G).target := by
    intro x hx
    rcases hx with ⟨q, hq, rfl⟩
    exact (actualRelativeNormalHomeomorph G).map_source
      (actualNormalClosedDisk_subset_strongNormalCore G ρ le_rfl hq.2).1
  have hcont : ContinuousOn (actualAmbientNormalRadius G) A :=
    (actualAmbientNormalRadius_continuousOn G).mono (fun x hx => htarget hx.1)
  have hpos : ∀ x ∈ A, 0 < actualAmbientNormalRadius G x := by
    intro x hx
    have hnonneg : 0 ≤ actualAmbientNormalRadius G x :=
      actualRelativeNormalRadius_nonneg G ((actualRelativeNormalHomeomorph G).symm x)
    have hne : actualAmbientNormalRadius G x ≠ 0 := by
      intro hz
      exact hx.2 (hU ((actualAmbientNormalRadius_eq_zero_iff G x (htarget hx.1)).mp hz))
    exact lt_of_le_of_ne hnonneg hne.symm
  obtain ⟨ε, hε, hbound⟩ := hA.exists_forall_le' hcont hpos
  let r := min (ρ / 2) (ε / 2)
  have hrpos : 0 < r := lt_min (half_pos hρ) (half_pos hε)
  have hrold : r ≤ ρ := (min_le_left _ _).trans (by linarith)
  refine ⟨r, hrpos, min_le_left _ _, ?_⟩
  intro x hx
  rcases hx with ⟨q, hq, rfl⟩
  by_contra hbad
  have hqC : actualRelativeNormalHomeomorph G q ∈ C :=
    ⟨q, ⟨hq.1, hq.2.trans hrold⟩, rfl⟩
  have hεq := hbound (actualRelativeNormalHomeomorph G q) ⟨hqC, hbad⟩
  rw [actualAmbientNormalRadius_realization G q
    (actualNormalClosedDisk_subset_strongNormalCore G r hrold hq.2).1] at hεq
  have hrε : r ≤ ε / 2 := min_le_right _ _
  linarith [hq.2]

/-- The actual infinite ends are supplied through their ORIGINAL ambient
end ranges. There is no compactness claim for these ends. -/
theorem exists_actualUniformDiskInsideOpen (G : Geometry d)
    (U : TopologicalSpace.Opens (Ambient d)) (hS : range (surfaceMap d) ⊆ (U : Set (Ambient d)))
    (hends : ∀ side : Bool, originalClosedEnd d side ⊆ (U : Set (Ambient d))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ r : ℝ, 0 < r ∧ r ≤ actualUniformNormalRadius G / 2 ∧
      actualNormalClosedDiskImage G r ⊆ (U : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨r, hr, hroldhalf, hcore⟩ := exists_actualCoreDiskInsideOpen G U hS
  have hrold : r ≤ actualUniformNormalRadius G := hroldhalf.trans (by
    linarith [(actualUniformNormalRadius_properties G).1])
  have hslice (side : Bool) : actualOriginalEndClosedRadialSlice G side r ⊆
      (U : Set (Ambient d)) := by
    intro x hx
    obtain ⟨c, t, v, hv, hpoint⟩ :=
      (actualOriginalEndClosedRadialSlice_mem_iff G side r
        (hrold.trans ((actualUniformNormalRadius_properties G).2.2 side)) x).mp hx
    apply hends side
    rw [originalClosedEnd_eq_range]
    exact ⟨(KnotHolonomy.Family.KnotTubeMap.tubeMap (endKnot (K := K) side) (c, v), t),
      hpoint.symm⟩
  refine ⟨r, hr, hroldhalf, ?_⟩
  rw [actualNormalClosedDiskImage_eq_union G r hrold]
  exact union_subset hcore (union_subset (hslice false) (hslice true))

/-- All geometric hypotheses of the auxiliary statement are now supplied by
THE constructed section for the given G and arbitrary E. -/
theorem exists_actualSectionUniformRadius (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ r : ℝ, 0 < r ∧ r ≤ actualUniformNormalRadius G / 2 ∧
      actualNormalClosedDiskImage G r ⊆ (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact exists_actualUniformDiskInsideOpen G (actualSectionNonzeroDomain G E)
    (actualSectionNonzeroDomain_surface G E) (actualSectionNonzeroDomain_originalClosedEnd G E)

/-- NEW E-dependent support radius; the old G-only choice is not modified. -/
def actualSectionUniformNormalRadius (G : Geometry d) (E : FramedSU2Bundle.{u} d G) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (exists_actualSectionUniformRadius G E).choose

theorem actualSectionUniformNormalRadius_properties (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    0 < actualSectionUniformNormalRadius G E ∧
      actualSectionUniformNormalRadius G E ≤ actualUniformNormalRadius G / 2 ∧
      actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E) ⊆
        (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (exists_actualSectionUniformRadius G E).choose_spec

def actualSectionNormalNeighborhood (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    TopologicalSpace.Opens (Ambient d) :=
  ⟨actualNormalOpenDiskImage G (actualSectionUniformNormalRadius G E),
    actualNormalOpenDiskImage_isOpen G _⟩

theorem actualSectionNormalNeighborhood_surface (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    range (surfaceMap d) ⊆ (actualSectionNormalNeighborhood G E : Set (Ambient d)) :=
  actualNormalOpenDiskImage_surface_subset G _ (actualSectionUniformNormalRadius_properties G E).1

theorem actualSectionNormalNeighborhood_closure_subset (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionNormalNeighborhood G E : Set (Ambient d)) ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) ∩
        (actualStrongInnerEndAmbientCore G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have h := actualSectionUniformNormalRadius_properties G E
  have hr : actualSectionUniformNormalRadius G E ≤ actualUniformNormalRadius G :=
    h.2.1.trans (by linarith [(actualUniformNormalRadius_properties G).1])
  have hc : closure (actualNormalOpenDiskImage G (actualSectionUniformNormalRadius G E)) ⊆
      actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E) :=
    closure_minimal (actualNormalOpenDiskImage_subset_closedImage G _)
      (actualNormalClosedDiskImage_isClosed G _ hr)
  exact subset_inter (hc.trans h.2.2)
    (hc.trans (actualNormalClosedDiskImage_subset_strongAmbientCore G _ hr))

theorem actualSectionNormalNeighborhood_subset_nonzero (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    (actualSectionNormalNeighborhood G E : Set (Ambient d)) ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) :=
  subset_closure.trans ((actualSectionNormalNeighborhood_closure_subset G E).trans inter_subset_left)

theorem actualSectionNormalNeighborhood_subset_old (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    (actualSectionNormalNeighborhood G E : Set (Ambient d)) ⊆
      (actualAngularNeighborhood G : Set (Ambient d)) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  change actualAmbientNormalRadius G x < actualUniformNormalRadius G
  have hxr : actualAmbientNormalRadius G x < actualSectionUniformNormalRadius G E := hx.2
  exact hxr.trans_le ((actualSectionUniformNormalRadius_properties G E).2.1.trans (by
    linarith [(actualUniformNormalRadius_properties G).1]))

theorem actualSectionNormalNeighborhood_closure_subset_finalCharts (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionNormalNeighborhood G E : Set (Ambient d)) ⊆
      ⋃ s : Surface d, (actualFinalNormalChart G s).chart.target := by
  intro x hx
  have hc := ((actualSectionNormalNeighborhood_closure_subset G E) hx).2
  obtain ⟨s, hs⟩ := actualFinalNormalChart_cover_core G x hc
  exact mem_iUnion.mpr ⟨s, hs⟩

/-- This is the explicit support range only. The original F_L identity on its
full original tube radius, all angles and all EndTime is left unchanged. -/
theorem actualSectionNormalNeighborhood_originalEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (side : Bool) (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < actualSectionUniformNormalRadius G E) :
    originalEndWithZero d side
      (KnotHolonomy.Family.KnotTubeMap.tubeMap (endKnot (K := K) side) (c, v), t) ∈
      actualSectionNormalNeighborhood G E := by
  apply actualNormalOpenDiskImage_originalEnd_mem G side c t v _ hv
  exact (actualSectionUniformNormalRadius_properties G E).2.1.trans (by
    linarith [(actualUniformNormalRadius_properties G).1])

end KnotHolonomy.ContractRevision20261026.NativeActualSectionNormalSupport
end

end

/- Exact frozen non-import body 3. -/
section

/-!
The physical Hermitian projector of the ACTUALLY CONSTRUCTED relative section
of the original arbitrary bundle E. No global frame, transport, splitting or
desired reduction is supplied as an input.

Joint regularity is proved first for the original bundle on any actual open
subset where a smooth section is nonzero. The concrete reduction then uses
the new E-dependent normal disk neighborhood already constructed from the
actual section; this keeps the neighborhood inside the final normal charts.
The older G-only radius and angular form remain unchanged.

Unexecuted proof candidate; imported new section/support candidates are not presumed
qualified. Native checking is performed only by the parent.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualFramedEndProjectors NativeActualRelativeAmbientSection
open NativeActualSectionNormalSupport

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualFrameHermitianPairing_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection_idempotent,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection_hermitian,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection_rank_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualSectionLineProjection_pullback_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeAmbientProjector,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeAmbientProjector_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeAmbientProjector_innerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction_projection,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction_neighborhood_subset_finalCharts,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction_outerEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction.actualRelativeNormalReduction_innerEnd
  ] do
    if env.contains name then
      throwError "Actual relative normal reduction declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "IFF" => (ModelWithCorners.prod (𝓡 4)
  (ModelWithCorners.prod 𝓘(ℝ, SU2Model) 𝓘(ℝ, SU2Model)))

section NativeBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)

/-- The FULL physical Hermitian pairing in an actual local frame, jointly in
the base and both vectors. It is derived from B.normSquare_smooth by complex
polarization, not from an assumed unitary frame. -/
theorem actualFrameHermitianPairing_contMDiffOn
    (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] :
    ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun z : M × (SU2Model × SU2Model) =>
        inner ℂ (e.symmL ℂ z.1 z.2.1) (e.symmL ℂ z.1 z.2.2))
      {z | z.1 ∈ e.baseSet} := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  let U : Set (M × (SU2Model × SU2Model)) := {z | z.1 ∈ e.baseSet}
  let Q : M × SU2Model → ℝ := fun z => ‖e.symmL ℂ z.1 z.2‖ ^ 2
  have hQ : ContMDiffOn IF 𝓘(ℝ) ∞ Q {z | z.1 ∈ e.baseSet} :=
    actualFrameQuadratic_contMDiffOn B e
  have ha : ContMDiffOn IFF 𝓘(ℝ, SU2Model) ∞
      (fun z : M × (SU2Model × SU2Model) => z.2.1) U :=
    (contMDiff_fst.comp contMDiff_snd).contMDiffOn
  have hb : ContMDiffOn IFF 𝓘(ℝ, SU2Model) ∞
      (fun z : M × (SU2Model × SU2Model) => z.2.2) U :=
    (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  have hI : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun _ : M × (SU2Model × SU2Model) => Complex.I) U := contMDiffOn_const
  have hplus : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun z : M × (SU2Model × SU2Model) => (Q (z.1, z.2.1 + z.2.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (ha.add hb)) (fun z hz => hz))
  have hminus : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun z : M × (SU2Model × SU2Model) => (Q (z.1, z.2.1 - z.2.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (ha.sub hb)) (fun z hz => hz))
  have hIplus : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun z : M × (SU2Model × SU2Model) =>
        (Q (z.1, z.2.1 + Complex.I • z.2.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (ha.add (hI.smul hb))) (fun z hz => hz))
  have hIminus : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun z : M × (SU2Model × SU2Model) =>
        (Q (z.1, z.2.1 - Complex.I • z.2.2) : ℂ)) U :=
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      (hQ.comp (contMDiffOn_fst.prodMk (ha.sub (hI.smul hb))) (fun z hz => hz))
  have h := ((hplus.sub hminus).add ((hIminus.sub hIplus).mul hI)).div₀
    (contMDiffOn_const : ContMDiffOn IFF 𝓘(ℝ, ℂ) ∞
      (fun _ : M × (SU2Model × SU2Model) => (4 : ℂ)) U)
    (by intro z hz; norm_num)
  apply h.congr
  intro z hz
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Q, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow,
    map_add, map_sub, map_smul, RCLike.I_to_complex] using
    (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)
      (e.symmL ℂ z.1 z.2.1) (e.symmL ℂ z.1 z.2.2))

/-- Orthogonal projection onto the actual section's physical complex line. -/
def actualSectionLineProjection (σ : ∀ x, B.Fiber x) (x : M) :
    B.Fiber x →L[ℂ] B.Fiber x :=
  (ℂ ∙ σ x).starProjection

theorem actualSectionLineProjection_apply (σ : ∀ x, B.Fiber x)
    (x : M) (v : B.Fiber x) :
    actualSectionLineProjection B σ x v =
      (inner ℂ (σ x) v / ((‖σ x‖ ^ 2 : ℝ) : ℂ)) • σ x :=
  Submodule.starProjection_singleton ℂ v

theorem actualSectionLineProjection_idempotent (σ : ∀ x, B.Fiber x)
    (x : M) (v : B.Fiber x) :
    actualSectionLineProjection B σ x (actualSectionLineProjection B σ x v) =
      actualSectionLineProjection B σ x v := by
  apply (Submodule.starProjection_eq_self_iff (K := ℂ ∙ σ x)).mpr
  exact Submodule.starProjection_apply_mem _ v

theorem actualSectionLineProjection_hermitian (σ : ∀ x, B.Fiber x)
    (x : M) (v w : B.Fiber x) :
    inner ℂ (actualSectionLineProjection B σ x v) w =
      inner ℂ v (actualSectionLineProjection B σ x w) :=
  Submodule.inner_starProjection_left_eq_right _ v w

theorem actualSectionLineProjection_rank_one (σ : ∀ x, B.Fiber x)
    (x : M) (hx : σ x ≠ 0) :
    Module.finrank ℂ
      (LinearMap.range (actualSectionLineProjection B σ x).toLinearMap) = 1 := by
  change Module.finrank ℂ (ℂ ∙ σ x).starProjection.range = 1
  rw [Submodule.range_starProjection]
  exact finrank_span_singleton hx

/-- The original open-inclusion pullback topology. The section and nonzero
conditions here are primitive intermediate hypotheses; the final G/E-only
constructor below supplies both from the actual relative section. -/
theorem actualSectionLineProjection_pullback_contMDiff
    (σ : ∀ x, B.Fiber x)
    (hσ : ContMDiff (𝓡 4) IF ∞
      (fun x : M => (TotalSpace.mk' SU2Model x (σ x) : TotalSpace SU2Model B.Fiber)))
    (U : TopologicalSpace.Opens M) (hnz : ∀ x : U, σ x.val ≠ 0) :
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
    letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
      (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
    ContMDiff IF IF ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (TotalSpace.mk' SU2Model (E := ((inc : U → M) *ᵖ B.Fiber)) z.proj
          (actualSectionLineProjection B σ z.proj.val z.snd))) := by
  letI : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : ContMDiffMap (𝓡 4) (𝓡 4) U M ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := B.Fiber) inc
  letI := VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := B.Fiber) inc
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model B.Fiber (𝓡 4) f
  letI := FiberBundle.chartedSpace (B := U) (HB := Model 4)
    (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
  have hbase : ContMDiff IF (𝓡 4) ∞
      (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => z.proj.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).comp
      (contMDiff_proj (F := SU2Model) (E := ((inc : U → M) *ᵖ B.Fiber))
        (IB := 𝓡 4) (n := ∞))
  change ContMDiff IF IF ∞
    (fun z : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
      (TotalSpace.mk' SU2Model (E := ((inc : U → M) *ᵖ B.Fiber)) z.proj
        (actualSectionLineProjection B σ z.proj.val z.snd)))
  intro z
  let e := trivializationAt SU2Model B.Fiber z.proj.val
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : z.proj.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model B.Fiber _
  have hσsource :
      (TotalSpace.mk' SU2Model z.proj.val (σ z.proj.val) : TotalSpace SU2Model B.Fiber)
        ∈ e.source := e.mem_source.mpr hx
  have hzsource : z ∈ ep.source := by
    apply ep.mem_source.mpr
    exact hx
  have hσtotal := hσ.comp hbase
  have hσcoord : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
      (fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (e (TotalSpace.mk' SU2Model y.proj.val (σ y.proj.val))).2) z :=
    ((e.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
      (f := fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        (TotalSpace.mk' SU2Model y.proj.val (σ y.proj.val) : TotalSpace SU2Model B.Fiber))
      (x₀ := z) hσsource).mp (hσtotal z)).2
  have hvcoord : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
      (fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) => (ep y).2) z :=
    ((ep.contMDiffAt_iff hzsource).mp
      (contMDiffAt_id : ContMDiffAt IF IF ∞
        (id : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) →
          TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber)) z)).2
  have hpair :=
    ((actualFrameHermitianPairing_contMDiffOn B e).contMDiffAt
      ((e.open_baseSet.preimage continuous_fst).mem_nhds hx)).comp z
        ((hbase z).prodMk (hσcoord.prodMk hvcoord))
  have hnear : ∀ᶠ y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) in 𝓝 z,
      y.proj.val ∈ e.baseSet :=
    (hbase z).continuousAt.eventually (e.open_baseSet.mem_nhds hx)
  have hinner : ContMDiffAt IF 𝓘(ℝ, ℂ) ∞
      (fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        inner ℂ (σ y.proj.val) y.snd) z := by
    apply hpair.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    have ha : e.symmL ℂ y.proj.val
        (e (TotalSpace.mk' SU2Model y.proj.val (σ y.proj.val))).2 = σ y.proj.val := by
      rw [e.symmL_apply hy, e.symm_apply_apply_mk hy]
    have hb : e.symmL ℂ y.proj.val (ep y).2 = y.snd := by
      change e.symmL ℂ y.proj.val (e ⟨y.proj.val, y.snd⟩).2 = y.snd
      rw [e.symmL_apply hy, e.symm_apply_apply_mk hy]
    change inner ℂ (σ y.proj.val) y.snd =
      inner ℂ (e.symmL ℂ y.proj.val
        (e (TotalSpace.mk' SU2Model y.proj.val (σ y.proj.val))).2)
        (e.symmL ℂ y.proj.val (ep y).2)
    rw [ha, hb]
  have hdenR := (B.normSquare_smooth.comp hσtotal) z
  have hden : ContMDiffAt IF 𝓘(ℝ, ℂ) ∞
      (fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
        ((‖σ y.proj.val‖ ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp z hdenR
  have hdennz : ((‖σ z.proj.val‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz z.proj)))
  have hcoord := (hinner.div₀ hden hdennz).smul hσcoord
  have houtput :
      (TotalSpace.mk' SU2Model (E := ((inc : U → M) *ᵖ B.Fiber)) z.proj
        (actualSectionLineProjection B σ z.proj.val z.snd)) ∈ ep.source := by
    apply ep.mem_source.mpr
    exact hx
  apply (ep.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := fun y : TotalSpace SU2Model ((inc : U → M) *ᵖ B.Fiber) =>
      (TotalSpace.mk' SU2Model (E := ((inc : U → M) *ᵖ B.Fiber)) y.proj
        (actualSectionLineProjection B σ y.proj.val y.snd)))
    (x₀ := z) houtput).mpr
  refine ⟨(contMDiff_proj (F := SU2Model)
    (E := ((inc : U → M) *ᵖ B.Fiber)) (IB := 𝓡 4) (n := ∞)) z, ?_⟩
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  change (e (TotalSpace.mk' SU2Model y.proj.val
      (actualSectionLineProjection B σ y.proj.val y.snd))).2 =
    (inner ℂ (σ y.proj.val) y.snd / ((‖σ y.proj.val‖ ^ 2 : ℝ) : ℂ)) •
      (e (TotalSpace.mk' SU2Model y.proj.val (σ y.proj.val))).2
  calc
    _ = e.continuousLinearMapAt ℂ y.proj.val
        (actualSectionLineProjection B σ y.proj.val y.snd) :=
      (e.continuousLinearMapAt_apply_of_mem (R := ℂ) hy _).symm
    _ = e.continuousLinearMapAt ℂ y.proj.val
        ((inner ℂ (σ y.proj.val) y.snd / ((‖σ y.proj.val‖ ^ 2 : ℝ) : ℂ)) •
          σ y.proj.val) := by rw [actualSectionLineProjection_apply]
    _ = (inner ℂ (σ y.proj.val) y.snd / ((‖σ y.proj.val‖ ^ 2 : ℝ) : ℂ)) •
        e.continuousLinearMapAt ℂ y.proj.val (σ y.proj.val) := map_smul _ _ _
    _ = _ := by rw [e.continuousLinearMapAt_apply_of_mem (R := ℂ) hy]

end NativeBundle

variable {K : Representative} {d : ImmersedDisk K}

/-- The physical projector of the selected G/E-only relative section. It is
defined on the entire original ambient space; rank one is used only where
the actual section is nonzero. -/
def actualRelativeAmbientProjector (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : Ambient d) : E.AmbientFiber x →L[ℂ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualSectionLineProjection E.bundle (actualRelativeAmbientSection G E) x

/-- At every point of the entire original outer ambient end, the actual
section projector is literally the given first-frame projector. -/
theorem actualRelativeAmbientProjector_outerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) :
    actualRelativeAmbientProjector G E (outerEnd d p) =
      actualFramedOuterProjector G E (outerEnd d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (ℂ ∙ actualRelativeAmbientSection G E (outerEnd d p)).starProjection =
    (ℂ ∙ E.outer.symmL ℂ (outerEnd d p)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)).starProjection
  rw [actualRelativeAmbientSection_outerEnd]

theorem actualRelativeAmbientProjector_innerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime) :
    actualRelativeAmbientProjector G E (innerEndMap d p) =
      actualFramedInnerProjector G E (innerEndMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (ℂ ∙ actualRelativeAmbientSection G E (innerEndMap d p)).starProjection =
    (ℂ ∙ E.inner.symmL ℂ (innerEndMap d p)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)).starProjection
  rw [actualRelativeAmbientSection_innerEnd]

/-- An ACTUAL NormalReduction of the original arbitrary E, on the E-dependent
normal neighborhood supplied from the actual section. The whole surface,
rank-one/Hermitian identities and original joint pullback smoothness are all
constructed, not assumptions of the final result. -/
def actualRelativeNormalReduction (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    ASDReference.NormalReduction E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  refine {
    neighborhood := actualSectionNormalNeighborhood G E
    contains_surface := actualSectionNormalNeighborhood_surface G E
    projection := fun q => actualRelativeAmbientProjector G E q.val
    idempotent := ?_
    hermitian := ?_
    rank_one := ?_
    smooth := ?_
  }
  · intro q v
    exact actualSectionLineProjection_idempotent E.bundle
      (actualRelativeAmbientSection G E) q.val v
  · intro q v w
    exact actualSectionLineProjection_hermitian E.bundle
      (actualRelativeAmbientSection G E) q.val v w
  · intro q
    apply actualSectionLineProjection_rank_one E.bundle
      (actualRelativeAmbientSection G E) q.val
    exact (actualSectionNonzeroDomain_mem G E q.val).mp
      (actualSectionNormalNeighborhood_subset_nonzero G E q.property)
  · have hs := actualRelativeAmbientSection_smooth G E
    change ContMDiff (𝓡 4) IF ∞
      (fun x : Ambient d =>
        (TotalSpace.mk' SU2Model x (actualRelativeAmbientSection G E x) :
          TotalSpace SU2Model E.AmbientFiber)) at hs
    exact actualSectionLineProjection_pullback_contMDiff E.bundle
      (actualRelativeAmbientSection G E) hs (actualSectionNormalNeighborhood G E)
      (fun q => (actualSectionNonzeroDomain_mem G E q.val).mp
        (actualSectionNormalNeighborhood_subset_nonzero G E q.property))

theorem actualRelativeNormalReduction_neighborhood (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    (actualRelativeNormalReduction G E).neighborhood = actualSectionNormalNeighborhood G E :=
  rfl

theorem actualRelativeNormalReduction_projection (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G)
    (q : (actualRelativeNormalReduction G E).neighborhood) :
    (actualRelativeNormalReduction G E).projection q = actualRelativeAmbientProjector G E q.val :=
  rfl

/-- This is the actual chart-cover requirement in AngularModelCondition,
proved for the selected reduction neighborhood, not for the whole ambient
nonzero locus. -/
theorem actualRelativeNormalReduction_neighborhood_subset_finalCharts (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    ((actualRelativeNormalReduction G E).neighborhood : Set (Ambient d)) ⊆
      ⋃ s : Surface d,
        (NativeActualFinalConeMetricData.actualFinalNormalChart G s).chart.target := by
  exact subset_closure.trans
    (actualSectionNormalNeighborhood_closure_subset_finalCharts G E)

/-- The original diagonal first line at every original outer-end time in the
actual reduction neighborhood. The ambient identity above holds on the whole
end; this theorem merely supplies the required subtype membership. -/
theorem actualRelativeNormalReduction_outerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : outerEnd d p ∈ (actualRelativeNormalReduction G E).neighborhood) (v : SU2Model) :
    letI := G.ambientCharts
    (actualRelativeNormalReduction G E).projection ⟨outerEnd d p, hp⟩
      (E.outer.symmL ℂ (outerEnd d p) v) =
        E.outer.symmL ℂ (outerEnd d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualRelativeNormalReduction_projection, actualRelativeAmbientProjector_outerEnd]
  exact actualFramedOuterProjector_originalEnd G E p v

theorem actualRelativeNormalReduction_innerEnd (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (p : UnitS3 × EndTime)
    (hp : innerEndMap d p ∈ (actualRelativeNormalReduction G E).neighborhood) (v : SU2Model) :
    letI := G.ambientCharts
    (actualRelativeNormalReduction G E).projection ⟨innerEndMap d p, hp⟩
      (E.inner.symmL ℂ (innerEndMap d p) v) =
        E.inner.symmL ℂ (innerEndMap d p)
          ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualRelativeNormalReduction_projection, actualRelativeAmbientProjector_innerEnd]
  exact actualFramedInnerProjector_originalEnd G E p v

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction
end

end

/- Exact frozen non-import body 4. -/
section

/-!
The NEW angular form for the actual arbitrary-E reduction on the SAME normal
realization. The original G-only cutoff/form remain unchanged. This file uses
rho_E chosen from the actual ambient section, and defines eta_E explicitly as
chi_E(actual radius) times the already proved genuine eta_G.

The exact identity chi_E * chi_G = chi_E follows from rho_E <= rho_G/2. Hence
all FINAL metric charts retain their literal original angular coefficient,
full tangent vectors, corrected plus-sign connection and original radius.
The actual closed half-disk supplies global smooth zero extension and ambient
support closure. The final original AngularModelCondition is proved for the
actual selected R, whose neighborhood is literally N_E, not the larger ambient
nonzero locus. This does not supply a reference connection or Thom/Euler data.

The actual section/support/reduction parents are research candidates when
this source is authored; no SOURCE, strict or completion credit is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeNormalAngularCartan NativeConeMetricNormalBounds
open NativeLiteralConePositiveTensor NativeLiteralConeLocalMetric
open NativeOriginalEndMetricCutoff NativeGivenGeometryChartConeMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeNormalRadius
open NativeActualUniformNormalSupport NativeActualPreferredBaseRestrictedNormalCharts
open NativeActualPreferredConeOverlap NativeActualStrongInnerEndAmbientNeighborhood
open NativeActualFinalConeMetricData NativeActualCutoffAngularForm
open NativeActualSectionNormalSupport NativeActualRelativeNormalReduction

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoffBump,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_contDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_one,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_nonzero_lt,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_properties,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularCutoff_mul_original,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualAmbientNormalRadius_contMDiffAt_off_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_nonzero_mem,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionClosedHalfDisk_subset_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_zero_off_closedDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_zero_off_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_coefficients_contDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_finalChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_metricData,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularAmbientSupport,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularAmbientSupport_subset_halfDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularAmbientSupport_closure_subset_closedHalfDisk,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularAmbientSupport_closure_subset_neighborhood,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularAmbientSupport_closure_subset_nonzero_core,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionCutoffAngularForm_originalEnd_scalar,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngularModelCondition,
    `KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm.actualSectionAngular_support_closure_in_reduction
  ] do
    if env.contains name then
      throwError "Actual section angular declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The new actual bump belongs to the new E-dependent support radius. -/
def actualSectionAngularCutoffBump (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    ContDiffBump (0 : ℝ) where
  rIn := actualSectionUniformNormalRadius G E / 4
  rOut := actualSectionUniformNormalRadius G E / 2
  rIn_pos := div_pos (actualSectionUniformNormalRadius_properties G E).1 (by norm_num)
  rIn_lt_rOut := by linarith [(actualSectionUniformNormalRadius_properties G E).1]

def actualSectionAngularCutoff (G : Geometry d) (E : FramedSU2Bundle.{u} d G) : ℝ → ℝ :=
  actualSectionAngularCutoffBump G E

theorem actualSectionAngularCutoff_contDiff (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    ContDiff ℝ ∞ (actualSectionAngularCutoff G E) :=
  (actualSectionAngularCutoffBump G E).contDiff

theorem actualSectionAngularCutoff_one (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : ℝ) (hx : 0 ≤ x) (hxr : x ≤ actualSectionUniformNormalRadius G E / 4) :
    actualSectionAngularCutoff G E x = 1 := by
  apply (actualSectionAngularCutoffBump G E).one_of_mem_closedBall
  change dist x 0 ≤ actualSectionUniformNormalRadius G E / 4
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx] using hxr

theorem actualSectionAngularCutoff_zero (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : ℝ) (hx : actualSectionUniformNormalRadius G E / 2 ≤ x) :
    actualSectionAngularCutoff G E x = 0 := by
  apply (actualSectionAngularCutoffBump G E).zero_of_le_dist
  change actualSectionUniformNormalRadius G E / 2 ≤ dist x 0
  have hx0 : 0 ≤ x := (half_pos (actualSectionUniformNormalRadius_properties G E).1).le.trans hx
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0] using hx

theorem actualSectionAngularCutoff_nonzero_lt (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (x : ℝ) (hx : actualSectionAngularCutoff G E x ≠ 0) :
    x < actualSectionUniformNormalRadius G E / 2 := by
  by_contra h
  exact hx (actualSectionAngularCutoff_zero G E x (le_of_not_gt h))

theorem actualSectionAngularCutoff_properties (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    ContDiff ℝ ∞ (actualSectionAngularCutoff G E) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 ≤ x → x ≤ r → actualSectionAngularCutoff G E x = 1) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, r ≤ x → actualSectionAngularCutoff G E x = 0) := by
  refine ⟨actualSectionAngularCutoff_contDiff G E, ?_, ?_⟩
  · exact ⟨actualSectionUniformNormalRadius G E / 4,
      div_pos (actualSectionUniformNormalRadius_properties G E).1 (by norm_num),
      actualSectionAngularCutoff_one G E⟩
  · exact ⟨actualSectionUniformNormalRadius G E / 2,
      half_pos (actualSectionUniformNormalRadius_properties G E).1,
      actualSectionAngularCutoff_zero G E⟩

/-- The two genuinely different cutoffs are connected by a proved product law.
The old cutoff is one wherever the new one is nonzero at a nonnegative radius. -/
theorem actualSectionAngularCutoff_mul_original (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (x : ℝ) (hx : 0 ≤ x) :
    actualSectionAngularCutoff G E x * actualAngularCutoff G x =
      actualSectionAngularCutoff G E x := by
  by_cases hc : actualSectionAngularCutoff G E x = 0
  · rw [hc, zero_mul]
  · have hsmall := actualSectionAngularCutoff_nonzero_lt G E x hc
    have hbound := (actualSectionUniformNormalRadius_properties G E).2.1
    have hold : actualAngularCutoff G x = 1 := actualAngularCutoff_one G x hx (by linarith)
    rw [hold, mul_one]

/-- Actual radius smoothness is used only off the original surface and inside
the actual realization target. It follows from an actual original chart,
not from installing a quotient norm or asserting sqrt is smooth at zero. -/
theorem actualAmbientNormalRadius_contMDiffAt_off_surface (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (x : Ambient d), x ∈ (actualRelativeNormalHomeomorph G).target →
      x ∉ range (surfaceMap d) →
      ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (actualAmbientNormalRadius G) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx hn
  obtain ⟨s, hs⟩ := actualPreferredRestrictedNormalChart_cover_realization G x hx
  let C := actualPreferredRestrictedNormalChart G s
  let z := C.chart.symm x
  have hz : z ∈ C.chart.source := C.chart.map_target hs
  have hnormal : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro h
    have hp := (C.surface_iff z hz).mpr h
    rw [C.chart.right_inv hs] at hp
    exact hn hp
  have hcoord (i : Fin 4) : ContDiffAt ℝ ∞ (fun w : Model 4 => w i) z :=
    (coordinateProjection i).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞ normalRadius z :=
    (((hcoord 2).pow 2).add ((hcoord 3).pow 2)).sqrt (normal_square_ne_zero z hnormal)
  have h := hr.contMDiffAt.comp x
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hs))
  apply h.congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds hs] with y hy
  exact actualPreferredChart_ambientRadius G s y hy

/-- Explicit NEW one-form on the original complement; the old form is retained
as its genuine supplier, with a proved cutoff product law in every chart. -/
def actualSectionCutoffAngularForm (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (q : Complement G) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  letI := G.ambientCharts
  exact actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) •
    actualCutoffAngularForm G q

theorem actualSectionCutoffAngularForm_apply (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (q : Complement G) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) q,
      actualSectionCutoffAngularForm G E q v =
        actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) *
          actualCutoffAngularForm G q v := by
  letI := G.ambientCharts
  intro v
  rfl

/-- Every nonzero new covector lies in the NEW actual open half-radius disk. -/
theorem actualSectionCutoffAngularForm_nonzero_mem (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (q : Complement G) :
    letI := G.ambientCharts
    actualSectionCutoffAngularForm G E q ≠ 0 →
      q.val ∈ actualNormalOpenDiskImage G (actualSectionUniformNormalRadius G E / 2) := by
  letI := G.ambientCharts
  intro hne
  have hold : actualCutoffAngularForm G q ≠ 0 := by
    intro h
    apply hne
    change actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) •
      actualCutoffAngularForm G q = 0
    rw [h, smul_zero]
  have hcut : actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) ≠ 0 := by
    intro h
    apply hne
    change actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) •
      actualCutoffAngularForm G q = 0
    rw [h, zero_smul]
  exact ⟨(actualCutoffAngularForm_nonzero_mem G q hold).1,
    actualSectionAngularCutoff_nonzero_lt G E _ hcut⟩

theorem actualSectionClosedHalfDisk_subset_neighborhood (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E / 2) ⊆
      (actualSectionNormalNeighborhood G E : Set (Ambient d)) := by
  have h := actualSectionUniformNormalRadius_properties G E
  apply actualClosedDiskImage_subset_larger_open G _ _ (half_lt_self h.1)
  linarith [h.2.1, (actualUniformNormalRadius_properties G).1]

theorem actualSectionCutoffAngularForm_zero_off_closedDisk (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (q : Complement G)
    (hq : q.val ∉ actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E / 2)) :
    letI := G.ambientCharts
    actualSectionCutoffAngularForm G E q = 0 := by
  letI := G.ambientCharts
  by_contra h
  exact hq ((actualNormalOpenDiskImage_subset_closedImage G _)
    (actualSectionCutoffAngularForm_nonzero_mem G E q h))

theorem actualSectionCutoffAngularForm_zero_off_neighborhood (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (q : Complement G)
    (hq : q.val ∉ actualSectionNormalNeighborhood G E) :
    letI := G.ambientCharts
    actualSectionCutoffAngularForm G E q = 0 :=
  actualSectionCutoffAngularForm_zero_off_closedDisk G E q
    (fun h => hq (actualSectionClosedHalfDisk_subset_neighborhood G E h))

/-- Actual global joint smoothness includes the complement of the closed
support disk. The ambient radius is not declared smooth outside its domain. -/
theorem actualSectionCutoffAngularForm_contMDiff (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) =>
        actualSectionCutoffAngularForm G E v.proj v.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) => v.proj) := contMDiff_proj _
  have hbase : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun v : TangentBundle (𝓡 4) (Complement G) => v.proj.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp hproj
  have hρ := actualSectionUniformNormalRadius_properties G E
  have hhalf : actualSectionUniformNormalRadius G E / 2 ≤ actualUniformNormalRadius G := by
    linarith [hρ.2.1, (actualUniformNormalRadius_properties G).1]
  intro q
  by_cases hq : q.proj.val ∈ actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E / 2)
  · have htarget := actualClosedDiskImage_subset_target G _ hhalf hq
    have hrad := (actualAmbientNormalRadius_contMDiffAt_off_surface G q.proj.val
      htarget q.proj.property).comp q (hbase q)
    have hscalar := (actualSectionAngularCutoff_contDiff G E).contDiffAt.contMDiffAt.comp q hrad
    have h := hscalar.mul ((actualCutoffAngularForm_contMDiff G) q)
    have hfun :
        (fun v : TangentBundle (𝓡 4) (Complement G) =>
          actualSectionCutoffAngularForm G E v.proj v.2) =
        (fun v : TangentBundle (𝓡 4) (Complement G) =>
          actualSectionAngularCutoff G E (actualAmbientNormalRadius G v.proj.val) *
            actualCutoffAngularForm G v.proj v.2) := by
      funext v
      exact actualSectionCutoffAngularForm_apply G E v.proj v.2
    rw [hfun]
    exact h
  · have hclosed := actualNormalClosedDiskImage_isClosed G _ hhalf
    have hnear := hbase.continuous.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds hq)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hnear] with v hv
    exact congrArg (fun A : TangentSpace (𝓡 4) v.proj →L[ℝ] ℝ => A v.2)
      (actualSectionCutoffAngularForm_zero_off_closedDisk G E v.proj hv)

/-- The original all-chart coefficient smoothness on the original complement. -/
theorem actualSectionCutoffAngularForm_coefficients_contDiffOn (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : Complement G) (i : Fin 4),
      ContDiffOn ℝ ∞
        (fun x : Model 4 => actualSectionCutoffAngularForm G E ((extChartAt (𝓡 4) q).symm x)
          (chartFrame q x i)) (extChartAt (𝓡 4) q).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q i
  exact ((actualSectionCutoffAngularForm_contMDiff G E).comp_contMDiffOn
    (BoundaryConeMetric.chartPushVector_contMDiffOn q
      (EuclideanSpace.basisFun (Fin 4) ℝ i))).contDiffOn

/-- Exact original full-vector formula in every final chart, including points
outside the NEW support disk (where the new scalar cutoff is actually zero). -/
theorem actualSectionCutoffAngularForm_finalChart (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (s : Surface d) (z : Model 4)
    (hz : z ∈ (actualFinalNormalChart G s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualSectionCutoffAngularForm G E (normalChartPoint G (actualFinalNormalChart G s) z hz hn)
      (normalChartVector G (actualFinalNormalChart G s) z hz hn v) =
      actualSectionAngularCutoff G E (normalRadius z) *
        (angularCoefficient z v +
          actualRelativeConnectionWholeModel G s (baseCoordinates z) (baseCoordinates v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := actualFinalNormalChart G s
  let q := normalChartPoint G C z hz hn
  have hq : q.val ∈ C.chart.target := C.chart.map_source hz
  have hp := actualFinalNormalChart_target_subset_preferred G s hq
  have hrad : actualAmbientNormalRadius G q.val = normalRadius z := by
    have h := actualPreferredChart_ambientRadius G s q.val hp
    change actualAmbientNormalRadius G (C.chart z) =
      normalRadius (C.chart.symm (C.chart z)) at h
    rw [C.chart.left_inv hz] at h
    exact h
  rw [actualSectionCutoffAngularForm_apply,
    actualCutoffAngularForm_finalChart G s z hz hn v, hrad, ← mul_assoc,
    actualSectionAngularCutoff_mul_original G E (normalRadius z) (Real.sqrt_nonneg _)]

theorem actualSectionCutoffAngularForm_metricData (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (nu : ℕ) (hnu : 0 < nu) (s : Surface d) (z : Model 4)
    (hz : z ∈ ((actualInnerConeMetricData G nu hnu).normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    actualSectionCutoffAngularForm G E
      (normalChartPoint G ((actualInnerConeMetricData G nu hnu).normalCharts s) z hz hn)
      (normalChartVector G ((actualInnerConeMetricData G nu hnu).normalCharts s) z hz hn v) =
      actualSectionAngularCutoff G E (normalRadius z) *
        (angularCoefficient z v +
          (actualInnerConeMetricData G nu hnu).normalConnections s
            (baseCoordinates z) (baseCoordinates v)) :=
  actualSectionCutoffAngularForm_finalChart G E s z hz hn v

/-- Actual ambient image of the support of the NEW covector section. -/
def actualSectionCutoffAngularAmbientSupport (G : Geometry d) (E : FramedSU2Bundle.{u} d G) :
    Set (Ambient d) := by
  letI := G.ambientCharts
  exact (Subtype.val : Complement G → Ambient d) '' {q | actualSectionCutoffAngularForm G E q ≠ 0}

theorem actualSectionCutoffAngularAmbientSupport_subset_halfDisk (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    actualSectionCutoffAngularAmbientSupport G E ⊆
      actualNormalOpenDiskImage G (actualSectionUniformNormalRadius G E / 2) := by
  letI := G.ambientCharts
  rintro x ⟨q, hq, rfl⟩
  exact actualSectionCutoffAngularForm_nonzero_mem G E q hq

theorem actualSectionCutoffAngularAmbientSupport_closure_subset_closedHalfDisk (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionCutoffAngularAmbientSupport G E) ⊆
      actualNormalClosedDiskImage G (actualSectionUniformNormalRadius G E / 2) := by
  have h := actualSectionUniformNormalRadius_properties G E
  apply closure_minimal
  · exact (actualSectionCutoffAngularAmbientSupport_subset_halfDisk G E).trans
      (actualNormalOpenDiskImage_subset_closedImage G _)
  · exact actualNormalClosedDiskImage_isClosed G _ (by
      linarith [h.2.1, (actualUniformNormalRadius_properties G).1])

theorem actualSectionCutoffAngularAmbientSupport_closure_subset_neighborhood (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionCutoffAngularAmbientSupport G E) ⊆
      (actualSectionNormalNeighborhood G E : Set (Ambient d)) :=
  (actualSectionCutoffAngularAmbientSupport_closure_subset_closedHalfDisk G E).trans
    (actualSectionClosedHalfDisk_subset_neighborhood G E)

theorem actualSectionCutoffAngularAmbientSupport_closure_subset_nonzero_core (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionCutoffAngularAmbientSupport G E) ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) ∩
        (actualStrongInnerEndAmbientCore G : Set (Ambient d)) :=
  ((actualSectionCutoffAngularAmbientSupport_closure_subset_neighborhood G E).trans
    subset_closure).trans (actualSectionNormalNeighborhood_closure_subset G E)

/-- Exact scalar expression on the full ORIGINAL end-tube radius, at every
original nonnegative time including zero. The complement membership is the
literal requirement that this actual one-form's base point lies off the surface. -/
theorem actualSectionCutoffAngularForm_originalEnd_scalar (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) (side : Bool) (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius (endKnot (K := K) side))
    (q : Complement G)
    (hq : q.val = originalEndWithZero d side
      (KnotHolonomy.Family.KnotTubeMap.tubeMap (endKnot (K := K) side) (c, v), t)) :
    letI := G.ambientCharts
    actualSectionCutoffAngularForm G E q =
      actualSectionAngularCutoff G E ‖v‖ • actualCutoffAngularForm G q := by
  letI := G.ambientCharts
  change actualSectionAngularCutoff G E (actualAmbientNormalRadius G q.val) •
    actualCutoffAngularForm G q = _
  have hrad : actualAmbientNormalRadius G q.val = ‖v‖ :=
    (congrArg (actualAmbientNormalRadius G) hq).trans
      (actualAmbientNormalRadius_originalEnd G side c t v hv)
  exact congrArg (fun r : ℝ => actualSectionAngularCutoff G E r • actualCutoffAngularForm G q) hrad

/-- The original predicate is actually instantiated by the chosen G/E data.
There is no input reduction, desired chart law or interface conclusion assumed. -/
theorem actualSectionAngularModelCondition (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (nu : ℕ) (hnu : 0 < nu) :
    ASDReference.AngularModelCondition E (actualInnerConeMetricData G nu hnu)
      (actualRelativeNormalReduction G E) (actualSectionAngularCutoff G E)
      (actualSectionCutoffAngularForm G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨hc, hnear, htail⟩ := actualSectionAngularCutoff_properties G E
  refine ⟨?_, hc, hnear, htail, ?_, ?_⟩
  · exact actualRelativeNormalReduction_neighborhood_subset_finalCharts G E
  · intro q hq
    apply actualSectionCutoffAngularForm_zero_off_neighborhood G E q
    simpa only [actualRelativeNormalReduction_neighborhood] using hq
  · exact actualSectionCutoffAngularForm_metricData G E nu hnu

/-- The ambient closure is controlled inside the SAME chosen reduction,
whose own closure remains in the actual fixed final chart family. -/
theorem actualSectionAngular_support_closure_in_reduction (G : Geometry d)
    (E : FramedSU2Bundle.{u} d G) :
    closure (actualSectionCutoffAngularAmbientSupport G E) ⊆
      ((actualRelativeNormalReduction G E).neighborhood : Set (Ambient d)) ∧
      closure ((actualRelativeNormalReduction G E).neighborhood : Set (Ambient d)) ⊆
        ⋃ s : Surface d, (actualFinalNormalChart G s).chart.target := by
  rw [actualRelativeNormalReduction_neighborhood]
  exact ⟨actualSectionCutoffAngularAmbientSupport_closure_subset_neighborhood G E,
    actualSectionNormalNeighborhood_closure_subset_finalCharts G E⟩

end KnotHolonomy.ContractRevision20261026.NativeActualSectionCutoffAngularForm
end

end
