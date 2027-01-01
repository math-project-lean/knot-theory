import KnotHolonomy.ContractRevision20261029.ProductL2SeparatedTests
import KnotHolonomy.ContractRevision20261029.ActualEndTensorTests
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeKernelPairing

/-! Extension of the original compact smooth spacetime tests to a
fixed vector in the SAME original spatial H. Time tests remain genuine
smooth compact tests supported in t > 1 and use their true derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.NativeL2SpatialTimeTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualEndTensorTests L2WeakPairingLimit ProductL2SeparatedTests

theorem originalTime_tail_memLp {h : ℝ → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) :
    MemLp (fun t : Completion.PositiveTime => h t.val) 2 nativeEndTailTimeMeasure := by
  have hm : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  exact ((hh.memLp_of_hasCompactSupport hc (μ := volume) (p := 2)).mono_measure
    Measure.restrict_le_self).comp_measurePreserving hm

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu)

private theorem separatedNativeTest_properties
    (f : Complement K → RealForm) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ f)
    (hfc : HasCompactSupport f) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞
      (fun p : Complement K × ℝ => h p.2 • f p.1) ∧
    HasCompactSupport (fun p : Complement K × ℝ => h p.2 • f p.1) ∧
    tsupport (fun p : Complement K × ℝ => h p.2 • f p.1) ⊆ {p | 1 < p.2} ∧
    ∀ p, actualTensorTestTimeDerivative K (fun p => h p.2 • f p.1) p =
      deriv h p.2 • f p.1 := by
  have hs : support (fun p : Complement K × ℝ => h p.2 • f p.1) ⊆
      tsupport f ×ˢ tsupport h := by
    intro p hp
    constructor
    · apply subset_tsupport f
      intro hz
      exact hp (by simp only [hz,smul_zero])
    · apply subset_tsupport h
      intro hz
      exact hp (by simp only [hz,zero_smul])
  have ht : tsupport (fun p : Complement K × ℝ => h p.2 • f p.1) ⊆
      tsupport f ×ˢ tsupport h :=
    closure_minimal hs ((isClosed_tsupport f).prod (isClosed_tsupport h))
  refine ⟨((contMDiff_iff_contDiff.mpr hh).comp contMDiff_snd).smul
    (hf.comp contMDiff_fst),
    HasCompactSupport.of_support_subset_isCompact (hfc.prod hhc) hs,
    fun p hp => hTail (ht hp).2,?_⟩
  intro p
  exact ((hh.differentiable (by simp) p.2).hasDerivAt.smul_const (f p.1)).deriv

include hnu in
/-- The already proved original compact-test equation extends to every
fixed vector in the original spatial H, without asking that vector to
belong to any operator domain. The original true time test is retained. -/
theorem nativeWeakEquation_spatialL2_test
    (U V Q : Complement K × Completion.PositiveTime → RealForm) (sigma : ℝ)
    (hU : MemLp U 2 ((patchedConeMeasure K nu).prod nativeEndTailTimeMeasure))
    (hV : MemLp V 2 ((patchedConeMeasure K nu).prod nativeEndTailTimeMeasure))
    (hQ : MemLp Q 2 ((patchedConeMeasure K nu).prod nativeEndTailTimeMeasure))
    (hweak : ∀ g : Complement K × ℝ → RealForm,
      ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g → HasCompactSupport g →
      tsupport g ⊆ {p | 1 < p.2} →
      -(∫ p, inner ℝ (U p) (actualTensorTestTimeDerivative K g (p.1,p.2.val))
          ∂(patchedConeMeasure K nu).prod nativeEndTailTimeMeasure) +
        sigma * (∫ p, inner ℝ (V p) (g (p.1,p.2.val))
          ∂(patchedConeMeasure K nu).prod nativeEndTailTimeMeasure) =
        ∫ p, inner ℝ (Q p) (g (p.1,p.2.val))
          ∂(patchedConeMeasure K nu).prod nativeEndTailTimeMeasure)
    (xi : H K nu) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    let mu := (patchedConeMeasure K nu).prod nativeEndTailTimeMeasure
    Integrable (fun p => inner ℝ (U p) (deriv h p.2.val • xi p.1)) mu ∧
    Integrable (fun p => inner ℝ (V p) (h p.2.val • xi p.1)) mu ∧
    Integrable (fun p => inner ℝ (Q p) (h p.2.val • xi p.1)) mu ∧
      -(∫ p, inner ℝ (U p) (deriv h p.2.val • xi p.1) ∂mu) +
        sigma * (∫ p, inner ℝ (V p) (h p.2.val • xi p.1) ∂mu) =
        ∫ p, inner ℝ (Q p) (h p.2.val • xi p.1) ∂mu := by
  dsimp only
  letI := patchedConeMeasure_isFinite K hnu
  letI : LocallyCompactSpace (Complement K) := (complement_isOpen K).locallyCompactSpace
  let mu := patchedConeMeasure K nu
  let tm := nativeEndTailTimeMeasure
  have hhm : MemLp (fun t : Completion.PositiveTime => h t.val) 2 tm :=
    originalTime_tail_memLp hh.continuous hhc
  have hhd : ContDiff ℝ ∞ (deriv h) := hh.deriv'
  have hdm : MemLp (fun t : Completion.PositiveTime => deriv h t.val) 2 tm :=
    originalTime_tail_memLp hhd.continuous hhc.deriv
  have hxim : MemLp (xi : Complement K → RealForm) 2 mu := Lp.memLp xi
  have ht := separatedL2_memLp mu tm hxim hhm
  have hdt := separatedL2_memLp mu tm hxim hdm
  refine ⟨memLp_two_inner_integrable _ hU hdt,
    memLp_two_inner_integrable _ hV ht,memLp_two_inner_integrable _ hQ ht,?_⟩
  have hd := nativeManifold_smoothCompact_L2_dense
    (M := Complement K) (F := RealForm) (𝓡 3) mu
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (hd xi)
  choose f hfv hfc hfs using hv
  have hfm (n : ℕ) : MemLp (f n) 2 mu :=
    (hfs n).continuous.memLp_of_hasCompactSupport (hfc n)
  have hfeq (n : ℕ) : (hfm n).toLp (f n) = v n := by
    apply Lp.ext
    exact (hfm n).coeFn_toLp.trans (hfv n).symm
  have hconv : Tendsto (fun n => eLpNorm (f n-(xi : Complement K → RealForm)) 2 mu)
      atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfm _ hxim).mp
    simpa only [hfeq,Lp.toLp_coeFn] using hlim
  have hlimTest := separatedL2_tendsto mu tm hfm hxim hhm hconv
  have hlimDeriv := separatedL2_tendsto mu tm hfm hxim hdm hconv
  have hA := tendsto_integral_inner_of_eLpNorm (mu.prod tm)
    (fun n => separatedL2_memLp mu tm (hfm n) hdm) hdt hU hlimDeriv
  have hB := tendsto_integral_inner_of_eLpNorm (mu.prod tm)
    (fun n => separatedL2_memLp mu tm (hfm n) hhm) ht hV hlimTest
  have hC := tendsto_integral_inner_of_eLpNorm (mu.prod tm)
    (fun n => separatedL2_memLp mu tm (hfm n) hhm) ht hQ hlimTest
  simp only [real_inner_comm] at hA hB hC
  have heq (n : ℕ) := separatedNativeTest_properties K (f n) (hfs n) (hfc n) h hh hhc hTail
  have hident (n : ℕ) :
      -(∫ p, inner ℝ (U p) (deriv h p.2.val • f n p.1) ∂mu.prod tm) +
        sigma * (∫ p, inner ℝ (V p) (h p.2.val • f n p.1) ∂mu.prod tm) =
        ∫ p, inner ℝ (Q p) (h p.2.val • f n p.1) ∂mu.prod tm := by
    have hw := hweak (fun p => h p.2 • f n p.1) (heq n).1 (heq n).2.1 (heq n).2.2.1
    simpa only [(heq n).2.2.2] using hw
  exact tendsto_nhds_unique (hA.neg.add (tendsto_const_nhds.mul hB))
    (by simpa only [hident] using hC)

#print axioms nativeWeakEquation_spatialL2_test
end KnotHolonomy.ContractRevision20261029.NativeL2SpatialTimeTests
end
