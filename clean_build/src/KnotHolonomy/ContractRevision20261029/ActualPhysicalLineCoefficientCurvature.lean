import KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
import KnotHolonomy.ContractRevision20261029.ActualPhysicalProjectedCurvatureTrace

/-!
The actual physical local line coefficient is differentiated with the genuine
native complex Leibniz law. The two scalar quadratic terms cancel because they
are the coefficients of the SAME actual line connection. Its full Cartan
derivative, including the true manifold Lie bracket, is the actual projected
ambient curvature trace. No curvature value or differential identity is input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedLocalCoefficient
open KnotHolonomy.ContractRevision20261029.ActualPhysicalReducedCoefficientRegularity
open KnotHolonomy.ContractRevision20261029.ActualPhysicalProjectedCurvatureTrace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalLineCoefficientCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- Complex scalar multiplication is smooth on the actual rank-two bundle,
in its original complex-linear trivializations. -/
theorem ambient_complex_smul_smoothOn
    (U : Set (Ambient d)) (f : Ambient d → ℂ) (s : (x : Ambient d) → E.AmbientFiber x)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ f U)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (f x • s x) : TotalSpace SU2Model E.AmbientFiber)) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  rw [contMDiffWithinAt_section]
  let e := trivializationAt SU2Model E.AmbientFiber x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber x
  have hsc := contMDiffWithinAt_section.mp (hs x hx)
  have hm := ((ContinuousLinearMap.lsmul ℝ ℂ (E := SU2Model)).contMDiff.contMDiffAt.comp_contMDiffWithinAt
    x (hf x hx)).clm_apply hsc
  apply hm.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact (e.linear ℂ hy).2 (f y) (s y)

/-- The original global SU2 complex Leibniz law holds on every actual local
smooth germ in the original rank-two model. Both germs are constructed. -/
theorem ambient_complexLeibniz_on_open
    (B : AmbientConnection E) (hSU2 : AmbientSU2Condition E B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (f : Ambient d → ℂ) (s : (x : Ambient d) → E.AmbientFiber x)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ f U)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U)
    (x : Ambient d) (hx : x ∈ U)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    B (fun y => f y • s y) x v = f x • B s x v + mvfderiv (𝓡 4) f x v • s x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  obtain ⟨g, hg, hgf⟩ := exists_smooth_function_germ_on_open (𝓡 4) hU hf hx
  obtain ⟨t, ht, hts⟩ := exists_smooth_section_germ_on_open (𝓡 4) (F := SU2Model) hU hs hx
  have hfs := ambient_complex_smul_smoothOn G E U f s hf hs
  have hgt := contMDiffOn_univ.mp
    (ambient_complex_smul_smoothOn G E Set.univ g t hg.contMDiffOn ht.contMDiffOn)
  have hD := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (ht.contMDiffAt.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hts
  have hprod : ∀ᶠ y in 𝓝 x, g y • t y = f y • s y := by
    filter_upwards [hgf, hts] with y hy hys
    rw [hy, hys]
  have hDprod := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hgt.contMDiffAt.mdifferentiableAt (by simp))
    ((hfs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hprod
  have hd : mvfderiv (𝓡 4) g x = mvfderiv (𝓡 4) f x := by
    unfold mvfderiv
    rw [hgf.mfderiv_eq, hgf.self_of_nhds]
    rfl
  have h := hSU2.1 g t hg ht x v
  rw [hDprod, hD, hgf.self_of_nhds, hts.self_of_nhds, hd] at h
  exact h

variable (R : NormalReduction E)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
variable (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (hP : ParallelReduction E R B)

include hB hSU2 hP

/-- Differentiate the actual scalar-action identity once, with the original
native derivative and actual coefficient smoothness already proved. -/
theorem iterated_physical_unit_derivative
    (j : Fin 2)
    (X Y : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ ambientReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    B (fun y => B (ambientReducedUnit G E R e j) y (Y y)) x (X x) =
      physicalLocalCoefficient G E R e B j x (Y x) •
        (physicalLocalCoefficient G E R e B j x (X x) • ambientReducedUnit G E R e j x) +
      mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (Y y)) x (X x) •
        ambientReducedUnit G E R e j x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let U := ambientReducedFrameDomain G E R e j
  let u := ambientReducedUnit G E R e j
  let ay : Ambient d → ℂ := fun y => physicalLocalCoefficient G E R e B j y (Y y)
  have hU := ambientReducedFrameDomain_open G E R e j
  have hu := ambientReducedUnit_smoothOn G E R e j
  have hay := physicalLocalCoefficient_apply_smoothOn G E R e B hB hP j Y hY.contMDiffOn
  have hDu := (actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU u hu).clm_bundle_apply
    hY.contMDiffOn
  have hayu := ambient_complex_smul_smoothOn G E U ay u hay hu
  have hrep : ∀ᶠ y in 𝓝 x, B u y (Y y) = ay y • u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact physicalLocalDerivative_scalar G E R e B hP j ⟨y,hy.1⟩ hy (Y y)
  have he := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hDu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hayu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hrep
  rw [congrArg (fun L => L (X x)) he,
    ambient_complexLeibniz_on_open G E B hSU2 U hU ay u hay hu x hx (X x),
    physicalLocalDerivative_scalar G E R e B hP j ⟨x,hx.1⟩ hx (X x)]

/-- True Cartan differentiation of the physical local line coefficient.
Only the two actual scalar quadratic terms cancel; the manifold bracket stays. -/
theorem physical_unit_curvature_cartan
    (j : Fin 2)
    (X Y : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ ambientReducedFrameDomain G E R e j) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ambientCurvatureAction E B X Y (ambientReducedUnit G E R e j) x =
      (mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (Y y)) x (X x) -
        mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (X y)) x (Y x) -
        physicalLocalCoefficient G E R e B j x (_root_.VectorField.mlieBracket (𝓡 4) X Y x)) •
        ambientReducedUnit G E R e j x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold ambientCurvatureAction
  rw [iterated_physical_unit_derivative G E R e B hB hSU2 hP j X Y hY x hx,
    iterated_physical_unit_derivative G E R e B hB hSU2 hP j Y X hX x hx,
    physicalLocalDerivative_scalar G E R e B hP j ⟨x,hx.1⟩ hx]
  simp only [smul_smul, sub_smul]
  module

/-- The actual physical coefficient has the projected native ambient
curvature as its literal full Cartan differential on the original surface. -/
theorem physicalLocalCoefficient_cartan_eq_trace
    (j : Fin 2) (p : Surface d) (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (hpe : surfaceMap d p ∈ e.baseSet)
    (X Y : letI := G.ambientCharts; (x : Ambient d) → TangentSpace (𝓡 4) x)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (Y y))
        (surfaceMap d p) (X (surfaceMap d p)) -
      mvfderiv (𝓡 4) (fun y => physicalLocalCoefficient G E R e B j y (X y))
        (surfaceMap d p) (Y (surfaceMap d p)) -
      physicalLocalCoefficient G E R e B j (surfaceMap d p)
        (_root_.VectorField.mlieBracket (𝓡 4) X Y (surfaceMap d p)) =
      LinearMap.trace ℂ (E.AmbientFiber (surfaceMap d p))
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 (surfaceMap d p) hpe
          (X (surfaceMap d p)) (Y (surfaceMap d p))).toLinearMap.comp
          (surfaceProjection E R p).toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := physical_unit_curvature_cartan G E R e B hB hSU2 hP j X Y hX hY
    (surfaceMap d p) ((ambientReducedFrameDomain_surface G E R e j p).mpr hp)
  rw [ambientCurvatureAction_unit_trace G E R e B hB hSU2 hP j p hp hpe X Y hX hY,
    ambientReducedUnit_surface G E R e j p] at h
  have hc := congrArg (fun w => inner ℂ (actualGenericReducedLocalUnit G E R e j p) w) h
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K,
    actualGenericReducedLocalUnit_norm G E R e j p hp] using hc.symm

#print axioms ambient_complexLeibniz_on_open
#print axioms iterated_physical_unit_derivative
#print axioms physical_unit_curvature_cartan
#print axioms physicalLocalCoefficient_cartan_eq_trace
end KnotHolonomy.ContractRevision20261029.ActualPhysicalLineCoefficientCurvature
end
