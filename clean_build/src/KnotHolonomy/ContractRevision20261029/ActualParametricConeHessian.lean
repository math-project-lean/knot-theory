import KnotHolonomy.ContractRevision20261029.ActualParametricConeConnection

/-! Joint smoothness and SAME support for the original native Hessian
on actual compact product tests. The scalar density/raised-vector row and
all three exterior rows retain the original connection and patched cone. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualParametricConeHessian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualParametricConeConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ x v, A x v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (g : Complement K × ℝ → RealForm)
  (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
  (hc : HasCompactSupport g)

/-- The original scalar divergence row, including its actual volume
factor and inverse-metric raised vectors, is jointly smooth. -/
theorem actualProductTestHessian_scalar_contMDiff :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ =>
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
          (actualProductTestCore K hnu z₀ g hg hc p.2).val).1 p.1) := by
  let alpha := fun t => (actualProductTestCore K hnu z₀ g hg hc t).val.2
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let rho := nativeConeCoordinateDensity K nu z₀
  have hi (i : Fin 3) : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ =>
        cov (fun x => rho x • alpha p.2 x (nativeConeRaisedCoordinate K nu z₀ x i))
          p.1 (complementCoordinateFrame K z₀ p.1 (Pi.single i 1))) := by
    have heval : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
        (fun p : Complement K × ℝ => alpha p.2 p.1 (nativeConeRaisedCoordinate K nu z₀ p.1 i)) :=
      actualConeParametric_reconstruct_contMDiff K hnu.ne' z₀ g hg
        (fun x => nativeConeRaisedCoordinate K nu z₀ x i)
        (nativeConeRaisedCoordinate_contMDiff K hnu.ne' z₀ i)
    have hflux := ((nativeConeCoordinateDensity_contMDiff K hnu.ne' z₀).comp
      (contMDiff_fst (I := 𝓡 3) (J := 𝓘(ℝ,ℝ)) (M := Complement K) (N := ℝ))).smul heval
    exact actualConeParametric_covariant_contMDiff K A hA hreg _ hflux
      (fun x => complementCoordinateFrame K z₀ x (Pi.single i 1))
      (complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1))
  have hsum : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ => ∑ i : Fin 3,
        cov (fun x => rho x • alpha p.2 x (nativeConeRaisedCoordinate K nu z₀ x i))
          p.1 (complementCoordinateFrame K z₀ p.1 (Pi.single i 1))) :=
    contMDiff_finsetSum (fun i _ => hi i)
  have h := ((nativeConeCoordinateDensity_inv_contMDiff K hnu.ne' z₀).comp
    (contMDiff_fst (I := 𝓡 3) (J := 𝓘(ℝ,ℝ)) (M := Complement K) (N := ℝ))).smul hsum
  apply h.congr
  intro p
  exact coneSmoothCoordinateDivergence_apply K hnu.ne' z₀ cov hcov (alpha p.2) p.1

include hreg in
/-- The actual exterior derivative on the same reconstructed one-form is
jointly smooth, by its original covariant Koszul formula. -/
theorem actualProductTestExterior_contMDiff
    (X Y : (x : Complement K) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) (Complement K))))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ =>
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (actualProductTestCore K hnu z₀ g hg hc p.2).val.2 p.1 (X p.1) (Y p.1)) := by
  let alpha := fun t => (actualProductTestCore K hnu z₀ g hg hc t).val.2
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let : IsManifold (𝓡 3) (minSmoothness ℝ 2) (Complement K) :=
    IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold (𝓡 3) (∞ + 1) (Complement K) :=
    by simpa using (inferInstance : IsManifold (𝓡 3) ∞ (Complement K))
  have hbr : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,VectorField.mlieBracket (𝓡 3) X Y x⟩ : TangentBundle (𝓡 3) (Complement K))) :=
    fun x => (hX x).mlieBracket_vectorField (hY x) (by simp)
  have hax := actualConeParametric_reconstruct_contMDiff K hnu.ne' z₀ g hg X hX
  have hay := actualConeParametric_reconstruct_contMDiff K hnu.ne' z₀ g hg Y hY
  have h1 := actualConeParametric_covariant_contMDiff K A hA hreg _ hay X hX
  have h2 := actualConeParametric_covariant_contMDiff K A hA hreg _ hax Y hY
  have h3 := actualConeParametric_reconstruct_contMDiff K hnu.ne' z₀ g hg _ hbr
  apply ((h1.sub h2).sub h3).congr
  intro p
  exact nativeCovariantExteriorDerivative_apply cov (alpha p.2)
    ((nativeSmoothOneForm_evaluation_contMDiff (alpha p.2)).mdifferentiable (by simp))
    ((hX p.1).mdifferentiableAt (by simp)) ((hY p.1).mdifferentiableAt (by simp))

/-- Every original spatial Hessian row is jointly smooth in the actual
patched frame. The scalar gradient and both cyclic exterior terms remain. -/
theorem actualProductTestHessian_spatial_contMDiff (i : Fin 3) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞
      (fun p : Complement K × ℝ =>
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
          (actualProductTestCore K hnu z₀ g hg hc p.2).val).2 p.1
          (patchedConeFrame K nu z₀ p.1 i)) := by
  have hscalar := (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0 :
    RealForm →L[ℝ] HilbertSU2).contMDiff.comp hg
  have hgrad := actualConeParametric_covariant_contMDiff K A hA hreg _ hscalar
    (fun x => patchedConeFrame K nu z₀ x i) (patchedConeFrame_contMDiff K hnu.ne' z₀ i)
  have hcurl := actualProductTestExterior_contMDiff K hnu z₀ A hA hreg g hg hc
    (fun x => patchedConeFrame K nu z₀ x (coneHodgeFirst i))
    (fun x => patchedConeFrame K nu z₀ x (coneHodgeSecond i))
    (patchedConeFrame_contMDiff K hnu.ne' z₀ (coneHodgeFirst i))
    (patchedConeFrame_contMDiff K hnu.ne' z₀ (coneHodgeSecond i))
  apply (hgrad.neg.add hcurl).congr
  intro p
  change -(hilbertNativeAdjointConnection (𝓡 3) A hA
      (actualProductTestCore K hnu z₀ g hg hc p.2).val.1 p.1 (patchedConeFrame K nu z₀ p.1 i)) +
      patchedConeHodgeTwo K nu z₀ p.1
        (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (actualProductTestCore K hnu z₀ g hg hc p.2).val.2 p.1)
        (patchedConeFrame K nu z₀ p.1 i) = _
  rw [patchedConeHodgeTwo_frame K hnu.ne']
  rfl

/-- The SAME original Hessian coordinate map, evaluated jointly on the
actual compact test curve, is smooth on the original product carrier. -/
theorem actualProductTestHessian_contMDiff :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞
      (fun p : Complement K × ℝ =>
        nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
          (actualProductTestCore K hnu z₀ g hg hc p.2) p.1) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.toContinuousLinearMap.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact actualProductTestHessian_scalar_contMDiff K hnu z₀ A hA hreg g hg hc
  · have h := actualProductTestHessian_spatial_contMDiff K hnu z₀ A hA hreg g hg hc j
    fin_cases j <;> exact h

/-- Locality of the original Hessian preserves the SAME joint support;
no independent time support or cutoff is supplied. -/
theorem actualProductTestHessian_tsupport :
    tsupport (fun p : Complement K × ℝ =>
      nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
        (actualProductTestCore K hnu z₀ g hg hc p.2) p.1) ⊆ tsupport g := by
  apply closure_minimal ?_ (isClosed_tsupport g)
  intro p hp
  by_contra hn
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto p.1)
  have hs : p.1 ∉ tsupport (fun x : Complement K => g (x,p.2)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he] with x hx
    exact hx
  have hB : tsupport (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
      (actualProductTestCore K hnu z₀ g hg hc p.2)) ⊆
      tsupport (fun x : Complement K => g (x,p.2)) := by
    have h := nativeConeExtendedHessian_tsupport K hnu.ne' z₀ A hA hreg
      (actualProductTestCore K hnu z₀ g hg hc p.2).val
    change tsupport (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
      (actualProductTestCore K hnu z₀ g hg hc p.2)) ⊆
      tsupport (nativeCompactCoreCoordinateMap K z₀ (actualProductTestCore K hnu z₀ g hg hc p.2)) at h
    rw [actualProductTestCore_coordinates] at h
    exact h
  exact hs (hB (subset_tsupport _ hp))

theorem actualProductTestHessian_hasCompactSupport :
    HasCompactSupport (fun p : Complement K × ℝ =>
      nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
        (actualProductTestCore K hnu z₀ g hg hc p.2) p.1) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (actualProductTestHessian_tsupport K hnu z₀ A hA hreg g hg hc)

/-- Actual product L2 for the same native Hessian test output. -/
theorem actualProductTestHessian_memLp :
    MemLp (fun p : Complement K × ℝ =>
      nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
        (actualProductTestCore K hnu z₀ g hg hc p.2) p.1) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  exact (actualProductTestHessian_contMDiff K hnu z₀ A hA hreg g hg hc).continuous.memLp_of_hasCompactSupport
    (actualProductTestHessian_hasCompactSupport K hnu z₀ A hA hreg g hg hc)

#print axioms actualProductTestHessian_contMDiff
#print axioms actualProductTestHessian_tsupport
#print axioms actualProductTestHessian_memLp
end KnotHolonomy.ContractRevision20261029.ActualParametricConeHessian
end
