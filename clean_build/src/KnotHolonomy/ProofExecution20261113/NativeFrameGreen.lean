import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "NATIVE_FRAME_GREEN:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.NativeFrameGreen
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout

 theorem exists_smooth_cutoff (K : Representative) (S : Set (Complement K)) (hS : IsCompact S) :
    ∃ chi : ConeSmoothSection K ℝ, HasCompactSupport (fun q => chi q) ∧
      ∃ V : Set (Complement K), IsOpen V ∧ S ⊆ V ∧ ∀ q ∈ V, chi q = 1 := by
  letI : SecondCountableTopology (Complement K) := sourceSecondCountable K
  letI : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  obtain ⟨W, hWo, hSW, hWu, hWc⟩ :=
    exists_open_between_and_isCompact_closure hS isOpen_univ (subset_univ S)
  obtain ⟨V, hVo, hSV, hVW, hVc⟩ :=
    exists_open_between_and_isCompact_closure hS hWo hSW
  obtain ⟨chi, hchi, hRange, hSupport, hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓡 3) (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  let chi' : ConeSmoothSection K ℝ :=
    ⟨chi, (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mpr hchi⟩
  refine ⟨chi', ?_, V, hVo, hSV, ?_⟩
  · change IsCompact (tsupport chi)
    rw [tsupport, hSupport]
    exact hWc
  · intro q hq
    exact (hOne q).mp (subset_closure hq)

 def testOneForm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (i : Fin 3) (psi : ConeSmoothSection K HilbertSU2) : ConeSmoothOneForm K HilbertSU2 := by
  let a : (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] HilbertSU2 :=
    fun q => (patchedConeCoframe K nu 1 q i).smulRight (psi q)
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (fun q => psi q) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp psi.contMDiff
  have he : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    exact (patchedConeCoframe_contMDiff K hnu 1 i).smul
      (hp.comp (Bundle.contMDiff_proj (TangentSpace (𝓡 3))))
  refine ⟨a, ?_⟩
  apply contMDiffOn_univ.mp
  apply local_tangentForm_section_contMDiffOn_of_evaluation Set.univ isOpen_univ a
  simpa using he.contMDiffOn

theorem testOneForm_full_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (i : Fin 3) (psi : ConeSmoothSection K HilbertSU2) :
    (fun q v => testOneForm K nu hnu i psi q v) =
      fun q v => patchedConeCoframe K nu 1 q i v • psi q := by
  rfl

def testDivergence (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (i : Fin 3) (psi : ConeSmoothSection K HilbertSU2) : ConeSmoothSection K HilbertSU2 :=
  coneSmoothCoordinateDivergence K hnu 1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) (testOneForm K nu hnu i psi)

theorem testDivergence_full_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (i : Fin 3) (psi : ConeSmoothSection K HilbertSU2) :
    (fun q => testDivergence K nu hnu A hA hreg i psi q) =
      fun q => coneSmoothCoordinateDivergence K hnu 1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) (testOneForm K nu hnu i psi) q := by
  rfl

theorem testDivergence_tsupport_subset (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (i : Fin 3) (psi : ConeSmoothSection K HilbertSU2) :
    tsupport (fun q => testDivergence K nu hnu A hA hreg i psi q) ⊆
      tsupport (fun q => psi q) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro q hq
  by_contra hnot
  have hp : (fun q => psi q) =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let alpha := testOneForm K nu hnu i psi
  have hz (j : Fin 3) :
      cov (fun x => nativeConeCoordinateDensity K nu 1 x •
        alpha x (nativeConeRaisedCoordinate K nu 1 x j)) q = 0 := by
    let beta : ConeSmoothSection K HilbertSU2 :=
      coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu 1)
        (nativeConeCoordinateDensity_contMDiff K hnu 1)
        (coneSmoothOneFormEvaluate K (fun x => nativeConeRaisedCoordinate K nu 1 x j)
          (nativeConeRaisedCoordinate_contMDiff K hnu 1 j) alpha)
    have hb := beta.contMDiff.mdifferentiableAt (x := q) (by simp)
    have he : (fun x => beta x) =ᶠ[𝓝 q] 0 := by
      filter_upwards [hp] with x hx
      simp [beta, alpha, testOneForm, hx]
    have hlocal := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hb
      (mdifferentiableAt_zeroSection ..) (Filter.univ_mem : (Set.univ : Set (Complement K)) ∈ 𝓝 q) he
    have hbeta : (fun x => beta x) = (fun x => nativeConeCoordinateDensity K nu 1 x •
        alpha x (nativeConeRaisedCoordinate K nu 1 x j)) := by
      funext x
      rfl
    rw [← hbeta]
    exact hlocal.trans (cov.isCovariantDerivativeOnUniv.zero (x := q))
  have hd : testDivergence K nu hnu A hA hreg i psi q = 0 := by
    rw [testDivergence, coneSmoothCoordinateDivergence_apply]
    change (nativeConeCoordinateDensity K nu 1 q)⁻¹ • ∑ j : Fin 3,
      cov (fun x => nativeConeCoordinateDensity K nu 1 x •
        alpha x (nativeConeRaisedCoordinate K nu 1 x j)) q
        (complementCoordinateFrame K 1 q (Pi.single j 1)) = 0
    simp only [hz, zero_apply, Finset.sum_const_zero, smul_zero]
  exact hq hd

theorem framePairing_eq_native (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (sigma psi : ConeSmoothSection K HilbertSU2) (i : Fin 3) (q : Complement K) :
    nativeConeOneFormInner K nu 1 q
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma q)
      (testOneForm K nu hnu i psi q) =
      ⟪hilbertNativeAdjointConnection (𝓡 3) A hA (fun p => sigma p) q
        (patchedConeFrame K nu 1 q i), psi q⟫_ℝ := by
  classical
  have hval (j : Fin 3) : testOneForm K nu hnu i psi q (patchedConeFrame K nu 1 q j) =
      (if i = j then (1 : ℝ) else 0) • psi q := by
    rw [show testOneForm K nu hnu i psi q (patchedConeFrame K nu 1 q j) =
      patchedConeCoframe K nu 1 q i (patchedConeFrame K nu 1 q j) • psi q from
      congrFun (congrFun (testOneForm_full_value K nu hnu i psi) q) _]
    rw [patchedConeCoframe_frame K hnu]
  simp only [nativeConeOneFormInner, nativeSmoothD0_apply, hval, real_inner_smul_right]
  simp

theorem frame_green_integral (K : Representative) (nu : ℝ) (hnu : 0 < nu)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (sigma psi : ConeSmoothSection K HilbertSU2)
    (hpsi : HasCompactSupport (fun q => psi q)) (i : Fin 3) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let f := fun q => ⟪cov (fun p => sigma p) q (patchedConeFrame K nu 1 q i), psi q⟫_ℝ
    let g := fun q => ⟪sigma q, testDivergence K nu hnu.ne' A hA hreg i psi q⟫_ℝ
    Integrable f (patchedConeMeasure K nu) ∧ Integrable g (patchedConeMeasure K nu) ∧
      (∫ q, f q ∂patchedConeMeasure K nu) = -(∫ q, g q ∂patchedConeMeasure K nu) := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let alpha := testOneForm K nu hnu.ne' i psi
  let div := testDivergence K nu hnu.ne' A hA hreg i psi
  obtain ⟨chi, hchi, V, hVo, hSV, hOne⟩ :=
    exists_smooth_cutoff K (tsupport (fun q => psi q)) hpsi
  have hchiSmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => chi q) :=
    (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp chi.contMDiff
  let cutSigma : ConeSmoothSection K HilbertSU2 :=
    coneSmoothSectionMultiply K (fun q => chi q) hchiSmooth sigma
  have hcut : HasCompactSupport (fun q => cutSigma q) := by
    apply hchi.mono
    intro q hq
    contrapose! hq
    simp only [mem_support, not_not] at hq ⊢
    simp [cutSigma, hq]
  have hlocal (q : Complement K) (hq : q ∈ tsupport (fun q => psi q)) :
      cov (fun p => cutSigma p) q = cov (fun p => sigma p) q := by
    have he : (fun p => cutSigma p) =ᶠ[𝓝 q] (fun p => sigma p) := by
      filter_upwards [hVo.mem_nhds (hSV hq)] with p hp
      simp [cutSigma, hOne p hp]
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cutSigma.contMDiff.mdifferentiableAt (by simp))
      (sigma.contMDiff.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set (Complement K)) ∈ 𝓝 q) he
  have hf : (fun q => nativeConeOneFormInner K nu 1 q
      (nativeSmoothD0 cov hcov cutSigma q) (alpha q)) =
      (fun q => ⟪cov (fun p => sigma p) q (patchedConeFrame K nu 1 q i), psi q⟫_ℝ) := by
    funext q
    rw [framePairing_eq_native K nu hnu.ne' A hA hreg cutSigma psi i q]
    by_cases hq : q ∈ tsupport (fun q => psi q)
    · rw [hlocal q hq]
    · have hp : psi q = 0 := (notMem_tsupport_iff_eventuallyEq.mp hq).self_of_nhds
      simp [hp]
  have hg : (fun q => ⟪cutSigma q, coneSmoothCoordinateDivergence K hnu.ne' 1 cov hcov alpha q⟫_ℝ) =
      (fun q => ⟪sigma q, div q⟫_ℝ) := by
    funext q
    change ⟪cutSigma q, div q⟫_ℝ = ⟪sigma q, div q⟫_ℝ
    by_cases hq : q ∈ tsupport (fun q => psi q)
    · simp [cutSigma, hOne q (hSV hq)]
    · have hd : div q = 0 := by
        apply notMem_support.mp
        intro hd
        exact hq (testDivergence_tsupport_subset K nu hnu.ne' A hA hreg i psi
          (subset_closure hd))
      simp [hd]
  have hgreen := nativeConeGaugeGreen_integral K hnu 1 A hA hreg cutSigma alpha hcut
  dsimp only at hgreen
  rw [hf, hg] at hgreen
  exact hgreen

end KnotHolonomy.ProofExecution20261113.NativeFrameGreen
run_cmd Lean.logInfo "NATIVE_FRAME_GREEN:SOURCE_EOF_NOT_PASS"
