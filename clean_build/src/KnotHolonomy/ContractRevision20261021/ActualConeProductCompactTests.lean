import KnotHolonomy.ContractRevision20261021.ActualConeCompactTestPairing

/-!
SOURCE ONLY. A genuine compact smooth RealForm test on the SAME original
cone complement times R supplies its own compact native-core slices and
its own literal time derivative. No derivative or H1 regularity of a
maximal-graph element is assumed. The native reconstruction uses the
actual patched cone coframe, not a replacement bundle or operator.

The final identity is an iterated scalar integral for every such product
test and the SAME maximal pair (u,w), including its entire nonzero source.
The physical four-dimensional J_sigma/Q_sigma transformation, the actual
product measure, and Fubini remain separate obligations. This file does
not identify a completed four-dimensional operator or prove H1 gain.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap ENNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualConeCompactTestPairing

variable (K : Representative)

/-- This is the ordinary derivative of the SAME test at fixed spatial
point. The next lemma identifies it with the actual product tangent map. -/
def actualProductTestTimeDerivative
    (g : Complement K × ℝ → RealForm) (p : Complement K × ℝ) : RealForm :=
  deriv (fun t : ℝ => g (p.1,t)) p.2

theorem actualProductTestTimeDerivative_eq_mvfderiv
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (p : Complement K × ℝ) :
    actualProductTestTimeDerivative K g p =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) g p (0,1) := by
  have h := mvfderiv_comp_apply
    (I := (𝓡 3).prod 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    (g := g) (f := fun t : ℝ => (p.1,t)) p.2
    ((hg p).mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  calc
    actualProductTestTimeDerivative K g p =
        mvfderiv 𝓘(ℝ,ℝ) (fun t : ℝ => g (p.1,t)) p.2 (1 : ℝ) := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = _ := by
      rw [mfderiv_prod_right] at h
      exact h

theorem actualProductUnitTime_contMDiff :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) ((𝓡 3).prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun p : Complement K × ℝ =>
        (⟨p,(0,1)⟩ : TangentBundle ((𝓡 3).prod 𝓘(ℝ,ℝ)) (Complement K × ℝ))) := by
  have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x : Complement K =>
        (⟨x,(0 : TangentSpace (𝓡 3) x)⟩ : TangentBundle (𝓡 3) (Complement K))) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))
  have h1 : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun t : ℝ => (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))).comp
    ((h0.comp contMDiff_fst).prodMk (h1.comp contMDiff_snd))

theorem actualProductTestTimeDerivative_contMDiff
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞
      (actualProductTestTimeDerivative K g) := by
  have he : actualProductTestTimeDerivative K g =
      fun p : Complement K × ℝ => mvfderiv ((𝓡 3).prod 𝓘(ℝ,ℝ)) g p (0,1) :=
    funext (actualProductTestTimeDerivative_eq_mvfderiv K g hg)
  rw [he]
  exact (mvfderiv_evaluation_contMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) g hg).comp
    (actualProductUnitTime_contMDiff K)

/-- Derivative locality preserves the SAME joint support. No smoothness
of an unknown section is used in this support argument. -/
theorem actualProductTestTimeDerivative_tsupport
    (g : Complement K × ℝ → RealForm) :
    tsupport (actualProductTestTimeDerivative K g) ⊆ tsupport g := by
  apply closure_minimal ?_ (isClosed_tsupport g)
  intro p hp
  by_contra hn
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    ((continuous_const.prodMk continuous_id).tendsto p.2)
  have hd : deriv (fun t : ℝ => g (p.1,t)) p.2 = 0 := by
    simpa only [Function.comp_def,id_eq,Pi.zero_apply,deriv_const] using he.deriv_eq
  exact hp hd

theorem actualProductTestTimeDerivative_hasCompactSupport
    (g : Complement K × ℝ → RealForm) (hc : HasCompactSupport g) :
    HasCompactSupport (actualProductTestTimeDerivative K g) :=
  hc.of_isClosed_subset (isClosed_tsupport _)
    (actualProductTestTimeDerivative_tsupport K g)

theorem actualProductTest_slice_contMDiff
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ (fun p => g (p,t)) :=
  hg.comp (contMDiff_id.prodMk contMDiff_const)

theorem actualProductTest_slice_hasCompactSupport
    (g : Complement K × ℝ → RealForm) (hc : HasCompactSupport g) (t : ℝ) :
    HasCompactSupport (fun p : Complement K => g (p,t)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro p hp
  exact ⟨(p,t),subset_tsupport g hp,rfl⟩

theorem actualProductTest_time_hasDerivAt
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (t : ℝ) (p : Complement K) :
    HasDerivAt (fun s : ℝ => g (p,s))
      (actualProductTestTimeDerivative K g (p,t)) t := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ => g (p,s)) := by
    apply contMDiff_iff_contDiff.mp
    exact hg.comp (contMDiff_const.prodMk contMDiff_id)
  exact (hs.differentiable (by simp) t).hasDerivAt

variable {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

/-- The literal reconstructed native core at time t, using the actual
patched coframe and the SAME coefficient test g. -/
def actualProductTestCore (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g) (t : ℝ) : nativeCompactSmoothCore K nu z₀ :=
  ⟨nativeSmoothExtendedFromCoordinates K hnu.ne' z₀
      (fun p => g (p,t)) (actualProductTest_slice_contMDiff K g hg t),
    nativeSmoothExtendedFromCoordinates_compact K hnu.ne' z₀
      (fun p => g (p,t)) (actualProductTest_slice_contMDiff K g hg t)
      (actualProductTest_slice_hasCompactSupport K g hc t)⟩

theorem actualProductTestCore_coordinates (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g) (t : ℝ) :
    nativeCompactCoreCoordinateMap K z₀ (actualProductTestCore K hnu z₀ g hg hc t) =
      fun p => g (p,t) :=
  nativeSmoothExtendedFromCoordinates_coordinates K hnu.ne' z₀
    (fun p => g (p,t)) (actualProductTest_slice_contMDiff K g hg t)

theorem actualProductTestCore_time_hasDerivAt
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g) (t : ℝ) (p : Complement K) :
    HasDerivAt
      (fun s => nativeCompactCoreCoordinateMap K z₀
        (actualProductTestCore K hnu z₀ g hg hc s) p)
      (actualProductTestTimeDerivative K g (p,t)) t := by
  have he : (fun s => nativeCompactCoreCoordinateMap K z₀
      (actualProductTestCore K hnu z₀ g hg hc s) p) = (fun s => g (p,s)) :=
    funext (fun s => congrFun (actualProductTestCore_coordinates K hnu z₀ g hg hc s) p)
  rw [he]
  exact actualProductTest_time_hasDerivAt K g hg t p

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem actualCoreHessian_inner_eq_integral (u : H K nu)
    (v : nativeCompactSmoothCore K nu z₀) :
    inner ℝ u (nativeCompactCoreHessianMap K hnu z₀ A hA hreg v) =
      ∫ p, inner ℝ (u p) (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg v p)
        ∂patchedConeMeasure K nu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he : (nativeCompactCoreHessianMap K hnu z₀ A hA hreg v : Complement K → RealForm)
      =ᵐ[patchedConeMeasure K nu] nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg v :=
    (nativeCompactCoreHessianCoordinateMap_memLp K hnu z₀ A hA hreg v).coeFn_toLp
  filter_upwards [he] with p hp
  rw [hp]

/-- Every actual compact smooth product test supplies the hypotheses of
the scalar time-pairing theorem. This keeps the SAME entire maximal pair
(u,w), the actual boundary Hessian, and the sign chi' u + sigma chi w. -/
theorem actualMaximalGraph_compactProductTest
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g)
    (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hchiCompact : HasCompactSupport chi)
    (sigma : ℝ) :
    (∫ t : ℝ,
      -(chi t * ∫ p, inner ℝ (u p) (actualProductTestTimeDerivative K g (p,t))
        ∂patchedConeMeasure K nu) +
      (sigma * chi t) * ∫ p, inner ℝ (u p)
        (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
          (actualProductTestCore K hnu z₀ g hg hc t) p) ∂patchedConeMeasure K nu) =
      ∫ t : ℝ,
        chiTime t * (∫ p, inner ℝ (u p) (g (p,t)) ∂patchedConeMeasure K nu) +
        (sigma * chi t) * (∫ p, inner ℝ (w p) (g (p,t)) ∂patchedConeMeasure K nu) := by
  have hcont : Continuous (fun z : ℝ × Complement K =>
      actualProductTestTimeDerivative K g (z.2,z.1)) :=
    (actualProductTestTimeDerivative_contMDiff K g hg).continuous.comp continuous_swap
  have hcompact : HasCompactSupport (fun z : ℝ × Complement K =>
      actualProductTestTimeDerivative K g (z.2,z.1)) :=
    (actualProductTestTimeDerivative_hasCompactSupport K g hc).comp_isClosedEmbedding
      (Homeomorph.prodComm ℝ (Complement K)).isClosedEmbedding
  have h := actualMaximalGraph_product_pairingTimeTest K hnu z₀ A hA hreg u w huw
    (actualProductTestCore K hnu z₀ g hg hc)
    (fun t p => actualProductTestTimeDerivative K g (p,t)) hcont hcompact
    (actualProductTestCore_time_hasDerivAt K hnu z₀ g hg hc)
    chi chiTime hchi hchiTime hchiCompact sigma
  simp_rw [actualCoreHessian_inner_eq_integral,inner_add_left,real_inner_smul_left,
    actualCore_inner_eq_integral,actualProductTestCore_coordinates] at h
  exact h

#print axioms actualProductTestTimeDerivative_eq_mvfderiv
#print axioms actualProductUnitTime_contMDiff
#print axioms actualProductTestTimeDerivative_contMDiff
#print axioms actualProductTestTimeDerivative_tsupport
#print axioms actualProductTestTimeDerivative_hasCompactSupport
#print axioms actualProductTest_slice_contMDiff
#print axioms actualProductTest_slice_hasCompactSupport
#print axioms actualProductTest_time_hasDerivAt
#print axioms actualProductTestCore_coordinates
#print axioms actualProductTestCore_time_hasDerivAt
#print axioms actualCoreHessian_inner_eq_integral
#print axioms actualMaximalGraph_compactProductTest
end KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
