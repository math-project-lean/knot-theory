import KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient

/-!
Regularity of the actual coefficient is derived from the smooth SAME ambient
native connection. On a genuine nonzero coordinate of its actual unit, it is
the quotient of the native derivative coordinate by the unit coordinate.
No smoothness of a separately prescribed scalar coefficient is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

local instance actualAmbientHomTopology :
    letI := G.ambientCharts; letI := G.ambientManifold;
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

local instance actualAmbientTrivialScalarTopology :
    TopologicalSpace (TotalSpace ℂ (Bundle.Trivial (Ambient d) ℂ)) :=
  Bundle.Trivial.topologicalSpace (Ambient d) ℂ

local instance actualSurfaceTrivialScalarTopology :
    TopologicalSpace (TotalSpace ℂ (Bundle.Trivial (Surface d) ℂ)) :=
  Bundle.Trivial.topologicalSpace (Surface d) ℂ

local instance actualAmbientScalarHomTopology :
    letI := G.ambientCharts; letI := G.ambientManifold;
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] ℂ)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] ℂ)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) ℂ (Bundle.Trivial (Ambient d) ℂ)

local instance actualSurfaceScalarHomTopology :
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    TopologicalSpace (TotalSpace (Model 2 →L[ℝ] ℂ)
      (fun y : Surface d => TangentSpace (𝓡 2) y →L[ℝ] ℂ)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 2) (TangentSpace (𝓡 2) (M := Surface d)) ℂ (Bundle.Trivial (Surface d) ℂ)

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable (B : AmbientConnection E)

/-- Scalar action is derived on the whole original ambient nonzero domain,
using the original rank-one property and the constructed actual unit. -/
theorem physicalLocalDerivative_scalar
    (hP : ParallelReduction E R B) (j : Fin 2) (x : R.neighborhood)
    (hx : x.val ∈ ambientReducedFrameDomain G E R e j)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x.val) :
    B (ambientReducedUnit G E R e j) x.val v =
      physicalLocalCoefficient G E R e B j x.val v • ambientReducedUnit G E R e j x.val := by
  letI := G.ambientCharts
  let u := ambientReducedUnit G E R e j x.val
  let D := B (ambientReducedUnit G E R e j) x.val v
  have hunit := ambientReducedUnit_fixed G E R e j x
  have hu_mem : u ∈ LinearMap.range (R.projection x).toLinearMap := ⟨u, hunit⟩
  have hu_norm : ‖u‖ = 1 := ambientReducedUnit_norm G E R e j x.val hx
  have hu_ne : u ≠ 0 := by
    intro hu
    rw [hu, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hr : LinearMap.range (R.projection x).toLinearMap = ℂ ∙ u :=
    _root_.eq_span_singleton_of_mem_of_finrank_eq_one (R.rank_one x) hu_mem hu_ne
  have hD : R.projection x D = D :=
    (congrArg (fun L => L v) (physicalLocalDerivative_fixed G E R e B hP j x hx)).symm
  have hDmem : D ∈ ℂ ∙ u := hr ▸ (show D ∈ LinearMap.range (R.projection x).toLinearMap from ⟨D,hD⟩)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hDmem
  change D = inner ℂ u D • u
  rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
  simp

/-- For any actual locally smooth tangent field, the physical local
coefficient evaluated on that field is smooth at the original point. -/
theorem physicalLocalCoefficient_apply_smoothAt
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B) (j : Fin 2)
    (X : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (x : Ambient d) (hx : x ∈ ambientReducedFrameDomain G E R e j)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (T% X) x) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞
      (fun y => physicalLocalCoefficient G E R e B j y (X y)) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨fun _ hz => (contDiffAt_inv ℝ hz).contMDiffAt⟩
  let U := ambientReducedFrameDomain G E R e j
  let u := ambientReducedUnit G E R e j
  let D : (x : Ambient d) → E.AmbientFiber x := fun x => B u x (X x)
  have hU : IsOpen U := ambientReducedFrameDomain_open G E R e j
  have hu := ambientReducedUnit_smoothOn G E R e j
  have hD := ((actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU u hu).contMDiffAt
    (hU.mem_nhds hx)).clm_bundle_apply hX
  have huC := ((e.contMDiffOn_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun x => (TotalSpace.mk' SU2Model x (u x) : TotalSpace SU2Model E.AmbientFiber))
    (show MapsTo (fun x => (TotalSpace.mk' SU2Model x (u x) :
      TotalSpace SU2Model E.AmbientFiber)) U e.source from
      fun x hx => e.mem_source.mpr hx.2.1)).mp hu).2
  have hDC := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun x => (TotalSpace.mk' SU2Model x (D x) : TotalSpace SU2Model E.AmbientFiber))
    (x₀ := x) (e.mem_source.mpr hx.2.1)).mp hD).2
  let cu : Ambient d → SU2Model := fun x => e.continuousLinearMapAt ℂ x (u x)
  let cd : Ambient d → SU2Model := fun x => e.continuousLinearMapAt ℂ x (D x)
  have hcu : ContMDiffOn (𝓡 4) 𝓘(ℝ,SU2Model) ∞ cu U := by
    apply huC.congr
    intro x hx
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx.2.1 _
  have hcd : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ cd x := by
    apply hDC.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy.2.1 _
  have hunit := ambientReducedUnit_norm G E R e j x hx
  have hcune : cu x ≠ 0 := by
    intro hz
    have hu0 := congrArg (e.symmL ℂ x) hz
    change e.symmL ℂ x (e.continuousLinearMapAt ℂ x (u x)) = e.symmL ℂ x 0 at hu0
    rw [e.symmL_continuousLinearMapAt hx.2.1, map_zero] at hu0
    change u x = 0 at hu0
    change ‖u x‖ = 1 at hunit
    rw [hu0, norm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨k,hk⟩ : ∃ k : Fin 2, cu x k ≠ 0 := by
    by_contra h
    apply hcune
    ext k
    exact not_not.mp (fun hne => h ⟨k,hne⟩)
  have huck : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun y => cu y k) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) k).restrictScalars ℝ).contMDiff.contMDiffAt.comp x
      (hcu.contMDiffAt (hU.mem_nhds hx))
  have hdck : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun y => cd y k) x :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) k).restrictScalars ℝ).contMDiff.contMDiffAt.comp x
      hcd
  have hquot := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hdck).clm_apply
    (huck.inv₀ hk)
  apply hquot.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx, huck.continuousAt.eventually_ne hk] with y hy hny
  have hscalar := physicalLocalDerivative_scalar G E R e B hP j ⟨y,hy.1⟩ hy (X y)
  have hc := congrArg (fun w : E.AmbientFiber y => e.continuousLinearMapAt ℂ y w k) hscalar
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul] at hc
  change cd y k = physicalLocalCoefficient G E R e B j y (X y) * cu y k at hc
  change physicalLocalCoefficient G E R e B j y (X y) = cd y k * (cu y k)⁻¹
  rw [hc, mul_assoc, mul_inv_cancel₀ hny, mul_one]

theorem physicalLocalCoefficient_apply_smoothOn
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B) (j : Fin 2)
    (X : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% X) (ambientReducedFrameDomain G E R e j)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞
      (fun x => physicalLocalCoefficient G E R e B j x (X x))
      (ambientReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  exact (physicalLocalCoefficient_apply_smoothAt G E R e B hB hP j X x hx
    (hX.contMDiffAt ((ambientReducedFrameDomain_open G E R e j).mem_nhds hx))).contMDiffWithinAt

/-- Smoothness of the actual complex-valued cotangent section, in the
canonical native Hom-bundle topology, derived from the coefficient proof. -/
theorem physicalLocalCoefficient_smoothOn
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B) (j : Fin 2) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] ℂ)) ∞
      (fun x => (TotalSpace.mk' (Model 4 →L[ℝ] ℂ) x
        (physicalLocalCoefficient G E R e B j x) :
        TotalSpace (Model 4 →L[ℝ] ℂ) (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] ℂ)))
      (ambientReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  suffices h : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] ℂ)) ∞
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] ℂ) y
        (physicalLocalCoefficient G E R e B j y) :
        TotalSpace (Model 4 →L[ℝ] ℂ) (fun z : Ambient d => TangentSpace (𝓡 4) z →L[ℝ] ℂ))) x by
    exact h.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] ℂ) ∞
    (fun y => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4)) ℂ
      (Bundle.Trivial (Ambient d) ℂ) x y x y (physicalLocalCoefficient G E R e B j y)) x
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let τ := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) x
  have hxτ : x ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ x
  have hframe : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (TotalSpace.mk' (Model 4) y (τ.symmL ℝ y w) : TangentBundle (𝓡 4) (Ambient d))) x := by
    have he := ((τ.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (τ.open_target.mem_nhds (τ.mem_target.mpr hxτ))).comp x
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
    apply he.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hxτ] with y hy
    rw [τ.symmL_apply hy]
    exact τ.mk_symm hy w
  have hvalue := physicalLocalCoefficient_apply_smoothAt G E R e B hB hP j
    (fun y => τ.symmL ℝ y w) x hx hframe
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq] using hvalue

/-- The same physical coefficient pulled back along the ORIGINAL surface
embedding is a genuine smooth native complex-valued one-form. -/
theorem physicalSurfaceCoefficient_smoothOn
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hP : ParallelReduction E R B) (j : Fin 2) :
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] ℂ)) ∞
      (fun p => (TotalSpace.mk' (Model 2 →L[ℝ] ℂ) p
        (physicalSurfaceCoefficient G E R e B j p) :
        TotalSpace (Model 2 →L[ℝ] ℂ) (fun q : Surface d => TangentSpace (𝓡 2) q →L[ℝ] ℂ)))
      (actualGenericReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  suffices h : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] ℂ)) ∞
      (fun q => (TotalSpace.mk' (Model 2 →L[ℝ] ℂ) q
        (physicalSurfaceCoefficient G E R e B j q) :
        TotalSpace (Model 2 →L[ℝ] ℂ) (fun z : Surface d => TangentSpace (𝓡 2) z →L[ℝ] ℂ))) p by
    exact h.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 2 →L[ℝ] ℂ) ∞
    (fun q => ContinuousLinearMap.inCoordinates (Model 2) (TangentSpace (𝓡 2)) ℂ
      (Bundle.Trivial (Surface d) ℂ) p q p q (physicalSurfaceCoefficient G E R e B j q)) p
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let τ := trivializationAt (Model 2) (TangentSpace (𝓡 2) (M := Surface d)) p
  have hpτ : p ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ p
  have hframe : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun q => (TotalSpace.mk' (Model 2) q (τ.symmL ℝ q w) : TangentBundle (𝓡 2) (Surface d))) p := by
    have he := ((τ.contMDiffOn_symm (IB := 𝓡 2) (n := ∞)).contMDiffAt
      (τ.open_target.mem_nhds (τ.mem_target.mpr hpτ))).comp p
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
    apply he.congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hpτ] with q hq
    rw [τ.symmL_apply hq]
    exact τ.mk_symm hq w
  have hpush := (G.surfaceEmbedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp p hframe
  have hA := ((physicalLocalCoefficient_smoothOn G E R e B hB hP j).contMDiffAt
    ((ambientReducedFrameDomain_open G E R e j).mem_nhds
      ((ambientReducedFrameDomain_surface G E R e j p).mpr hp))).comp p
    G.surfaceEmbedding.contMDiff.contMDiffAt
  have hval := ContMDiffAt.clm_bundle_apply (F₂ := ℂ)
    (E₂ := Bundle.Trivial (Ambient d) ℂ) (b := surfaceMap d) hA hpush
  simp only [contMDiffAt_totalSpace] at hval
  have hscalar := hval.2
  change ContMDiffAt (𝓡 2) 𝓘(ℝ,ℂ) ∞
    (fun q => physicalLocalCoefficient G E R e B j (surfaceMap d q)
      (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) q (τ.symmL ℝ q w))) p at hscalar
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, physicalSurfaceCoefficient,
    tangentMap] using hscalar

#print axioms physicalLocalDerivative_scalar
#print axioms physicalLocalCoefficient_apply_smoothAt
#print axioms physicalLocalCoefficient_apply_smoothOn
#print axioms physicalLocalCoefficient_smoothOn
#print axioms physicalSurfaceCoefficient_smoothOn
end KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
end
