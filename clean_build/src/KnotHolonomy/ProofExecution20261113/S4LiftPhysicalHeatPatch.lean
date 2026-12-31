import KnotHolonomy.ProofExecution20261113.S4ProjectedNativeDiracChartCompatibility
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4LiftPhysicalHeatPatch

universe u


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B663:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_915510ecaccb_B663_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B663" then
    IO.FS.withFile "B663_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev CoordPair := E4 × E4
private abbrev SpherePair := Sphere × Sphere

private def branchChart (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem branchTarget (c : Bool) : (branchChart c).target = univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem actualZeroChart (x : E4) :
    sphereMap false x = RoundS4CyclicGeometry.chartZero x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * x j) / (1 + ‖x‖ ^ 2) = (RoundS4CyclicGeometry.chartZeroAmbient x).ofLp j.succ
    fin_cases j <;> rfl

private theorem actualInfinityChart (x : E4) :
    sphereMap true x = RoundS4CyclicGeometry.chartInfinity x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * S4StereographicMetric.reflection x j) / (1 + ‖x‖ ^ 2) =
      (RoundS4CyclicGeometry.chartInfinityAmbient x).ofLp j.succ
    fin_cases j <;>
      simp [S4StereographicMetric.reflection, RoundS4CyclicGeometry.chartInfinityAmbient] <;>
      ring

private theorem branchInverse (c : Bool) (x : E4) :
    (branchChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans (actualZeroChart x).symm
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (actualInfinityChart x).symm

private theorem branchSource (c : Bool) : (branchChart c).source = range (sphereMap c) := by
  ext p
  constructor
  · intro hp
    refine ⟨branchChart c p, ?_⟩
    rw [← branchInverse c]
    exact (branchChart c).left_inv hp
  · rintro ⟨x, rfl⟩
    rw [← branchInverse c]
    exact (branchChart c).map_target (by rw [branchTarget]; exact mem_univ _)

private def patchRead (c : Bool) (q : Sphere) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem patchRead_eq (c : Bool) (q : Sphere) :
    patchRead c q = branchChart c q := by
  cases c <;> rfl

private theorem patchRead_apply (c : Bool) (x : E4) : patchRead c (sphereMap c x) = x := by
  rw [patchRead_eq, ← branchInverse c]
  exact (branchChart c).right_inv (by rw [branchTarget]; exact mem_univ _)

private theorem sphereMap_patchRead {c : Bool} {q : Sphere} (hq : q ∈ range (sphereMap c)) :
    sphereMap c (patchRead c q) = q := by
  obtain ⟨x, rfl⟩ := hq
  rw [patchRead_apply]

private theorem patchRead_smooth (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (patchRead c) (range (sphereMap c)) := by
  rw [← branchSource c]
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

private def patchToSphere (c : Bool) (w : CoordPair) : SpherePair :=
  (sphereMap c w.1, sphereMap c w.2)

private def patchDomain (c : Bool) : Set SpherePair :=
  range (sphereMap c) ×ˢ range (sphereMap c)

private theorem patchDomain_open (c : Bool) : IsOpen (patchDomain c) := by
  unfold patchDomain
  rw [← branchSource c]
  exact (branchChart c).open_source.prod (branchChart c).open_source

private theorem patchToSphere_continuous (c : Bool) : Continuous (patchToSphere c) :=
  ((sphereMap_smooth c ∞).continuous.comp continuous_fst).prodMk
    ((sphereMap_smooth c ∞).continuous.comp continuous_snd)

private theorem patchRead_pair_smooth (c : Bool) :
    ContMDiffOn ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, CoordPair) ∞
      (fun q : SpherePair => (patchRead c q.1, patchRead c q.2)) (patchDomain c) :=
  ((patchRead_smooth c).comp contMDiff_fst.contMDiffOn (fun _ h => h.1)).prodMk_space
    ((patchRead_smooth c).comp contMDiff_snd.contMDiffOn (fun _ h => h.2))

run_cmd recordBoundary "BOTH_ORIGINAL_OPEN_CHARTS_AND_SMOOTH_READ"

section Patch

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

private abbrev Operator := F →L[ℂ] F
private abbrev PatchField := ℝ → CoordPair → @Operator F _ _
private abbrev AmbientPatchField := ℝ → SpherePair → @Operator F _ _

private def patchLift (c : Bool) (f : @PatchField F _ _) (t : ℝ)
    (q : SpherePair) : @Operator F _ _ := by
  classical
  exact if q.1 ∈ range (sphereMap c) ∧ q.2 ∈ range (sphereMap c) then
    f t (patchRead c q.1, patchRead c q.2) else 0

omit [NormedSpace ℝ F] in
private theorem patchLift_read (c : Bool) (f : @PatchField F _ _) (t : ℝ)
    {q : SpherePair} (hq : q ∈ patchDomain c) :
    patchLift c f t q = f t (patchRead c q.1, patchRead c q.2) := by
  classical
  exact ite_eq_left hq

omit [NormedSpace ℝ F] in
private theorem patchLift_zeroChart (c : Bool) (f : @PatchField F _ _) (t : ℝ)
    {q : SpherePair} (hq : q ∉ patchDomain c) : patchLift c f t q = 0 := by
  classical
  exact ite_eq_right hq

omit [NormedSpace ℝ F] in
private theorem patchLift_value (c : Bool) (f : @PatchField F _ _) (t : ℝ) (w : CoordPair) :
    patchLift c f t (patchToSphere c w) = f t w := by
  have hw : patchToSphere c w ∈ patchDomain c := ⟨mem_range_self w.1, mem_range_self w.2⟩
  rw [patchLift_read c f t hw]
  change f t (patchRead c (sphereMap c w.1), patchRead c (sphereMap c w.2)) = f t w
  rw [patchRead_apply, patchRead_apply]

omit [NormedSpace ℝ F] in
private theorem patchLift_off (c : Bool) {K : Set CoordPair} {f : @PatchField F _ _} {t : ℝ}
    (hf : ∀ w ∉ K, f t w = 0) {q : SpherePair} (hq : q ∉ patchToSphere c '' K) :
    patchLift c f t q = 0 := by
  by_cases hm : q ∈ patchDomain c
  · have heq : patchToSphere c (patchRead c q.1, patchRead c q.2) = q :=
      Prod.ext (sphereMap_patchRead hm.1) (sphereMap_patchRead hm.2)
    have hout : (patchRead c q.1, patchRead c q.2) ∉ K :=
      fun h => hq ⟨_, h, heq⟩
    exact (patchLift_read c f t hm).trans (hf _ hout)
  · exact patchLift_zeroChart c f t hm

private theorem patchLift_joint_smooth (c : Bool) {K : Set CoordPair} (hK : IsCompact K)
    {f : @PatchField F _ _} {t : ℝ} (v : F) (hf : ContDiff ℝ ∞ (fun w => f t w v))
    (hOff : ∀ w ∉ K, f t w = 0) :
    ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F) ∞ (fun q : SpherePair => patchLift c f t q v) := by
  intro q
  by_cases hq : q ∈ patchDomain c
  · have hComp : ContMDiffOn ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F) ∞
        (fun q : SpherePair => f t (patchRead c q.1, patchRead c q.2) v) (patchDomain c) :=
      hf.contMDiff.comp_contMDiffOn (patchRead_pair_smooth c)
    have hLocal : (fun q : SpherePair => patchLift c f t q v) =ᶠ[𝓝 q]
        (fun y : SpherePair => f t (patchRead c y.1, patchRead c y.2) v) := by
      filter_upwards [(patchDomain_open c).mem_nhds hq] with y hy
      rw [patchLift_read c f t hy]
    exact (hComp.contMDiffAt ((patchDomain_open c).mem_nhds hq)).congr_of_eventuallyEq hLocal
  · have hClosed : IsClosed (patchToSphere c '' K) :=
      (hK.image (patchToSphere_continuous c)).isClosed
    have hOutside : q ∉ patchToSphere c '' K := by
      rintro ⟨w, _, rfl⟩
      exact hq ⟨mem_range_self w.1, mem_range_self w.2⟩
    have hLocal : (fun q : SpherePair => patchLift c f t q v) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hClosed.isOpen_compl.mem_nhds hOutside] with y hy
      rw [patchLift_off c hOff hy, zero_apply]
    exact contMDiffAt_const.congr_of_eventuallyEq hLocal

private theorem patchLift_slice (c : Bool) {K : Set CoordPair} (hK : IsCompact K)
    {f : @PatchField F _ _} {t : ℝ} {v : F}
    (hJoint : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F) ∞
      (fun q : SpherePair => patchLift c f t q v))
    (hOff : ∀ w ∉ K, f t w = 0) (y : Sphere) :
    ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (fun x : Sphere => patchLift c f t (x,y) v) ∧
    tsupport (fun x : Sphere => patchLift c f t (x,y) v) ⊆
      {x : Sphere | (x,y) ∈ patchToSphere c '' K} := by
  have hSlice : ContMDiff (𝓡 4) ((𝓡 4).prod (𝓡 4)) ∞ (fun x : Sphere => (x,y)) :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨hJoint.comp hSlice, closure_minimal ?_ ?_⟩
  · intro x hx
    by_contra hOut
    apply hx
    change patchLift c f t (x,y) v = 0
    rw [patchLift_off c hOff hOut, zero_apply]
  · exact (hK.image (patchToSphere_continuous c)).isClosed.preimage
      (continuous_id.prodMk continuous_const)

private theorem patchLift_time_deriv (c : Bool) {k dk : @PatchField F _ _} {t : ℝ} {v : F}
    (hTime : ∀ w : CoordPair, HasDerivAt (fun s => k s w v) (dk t w v) t)
    (q : SpherePair) :
    HasDerivAt (fun s => patchLift c k s q v) (patchLift c dk t q v) t := by
  by_cases hq : q ∈ patchDomain c
  · simpa only [patchLift_read c k _ hq, patchLift_read c dk _ hq] using
      hTime (patchRead c q.1, patchRead c q.2)
  · simpa only [patchLift_zeroChart c k _ hq, patchLift_zeroChart c dk _ hq,
      zero_apply] using (hasDerivAt_const t (0 : F))

end Patch

run_cmd recordBoundary "EXACT_PATCH_VALUES_AND_GLOBAL_SMOOTH_SUPPORT"

section Square

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

private theorem assemblePatch
    (c : Bool) (O : Set E4) (P : Sphere → @Operator F _ _)
    (Dp : (E4 → F) → E4 → F) (Dnat : (Sphere → F) → Sphere → F)
    (hNative : ∀ (f : Sphere → F), ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f →
      (∀ q : Sphere, q ∉ tsupport f → Dnat (Dnat f) q = 0) ∧
      (∀ x ∈ O, Dnat (Dnat f) (sphereMap c x) = Dp (Dp (fun y => f (sphereMap c y))) x))
    (K : Set CoordPair) (hK : IsCompact K) (hKO : K ⊆ O ×ˢ O)
    (k dk r : @PatchField F _ _)
    (hk : ∀ (t : ℝ), 0 < t → ∀ v : F, ContDiff ℝ ∞ (fun w : CoordPair => k t w v))
    (hZero : ∀ (t : ℝ), 0 < t → ∀ w : CoordPair, w ∉ K →
      k t w = 0 ∧ dk t w = 0 ∧ r t w = 0)
    (hProject : ∀ (t : ℝ), 0 < t → ∀ (w : CoordPair) (v : F),
      P (sphereMap c w.1) (k t w v) = k t w v ∧
      k t w (P (sphereMap c w.2) v) = k t w v)
    (hResidual : ∀ (t : ℝ), 0 < t → ∀ (w : CoordPair) (v : F),
      HasDerivAt (fun s : ℝ => k s w v) (dk t w v) t ∧
      dk t w v + Dp (Dp (fun x : E4 => k t (x,w.2) v)) w.1 = r t w v) :
    let L := patchLift c k
    let LD := patchLift c dk
    let R := patchLift c r
    let KG := patchToSphere c '' K
    IsCompact KG ∧
    (∀ (t : ℝ) (w : CoordPair), L t (patchToSphere c w) = k t w ∧
      LD t (patchToSphere c w) = dk t w ∧ R t (patchToSphere c w) = r t w) ∧
    (∀ (t : ℝ), 0 < t → ∀ w : SpherePair, w ∉ KG → L t w = 0 ∧ LD t w = 0 ∧ R t w = 0) ∧
    (∀ (t : ℝ), 0 < t → ∀ v : F,
      ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F) ∞ (fun w : SpherePair => L t w v) ∧
      ∀ y : Sphere,
        ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (fun x : Sphere => L t (x,y) v) ∧
        tsupport (fun x : Sphere => L t (x,y) v) ⊆ {x : Sphere | (x,y) ∈ KG}) ∧
    (∀ (t : ℝ), 0 < t → ∀ (w : SpherePair) (v : F),
      P w.1 (L t w v) = L t w v ∧ L t w (P w.2 v) = L t w v) ∧
    ∀ (t : ℝ), 0 < t → ∀ (w : SpherePair) (v : F),
      HasDerivAt (fun s : ℝ => L s w v) (LD t w v) t ∧
      LD t w v + Dnat (Dnat (fun x : Sphere => L t (x,w.2) v)) w.1 = R t w v := by
  dsimp only
  have hOff (t : ℝ) (ht : 0 < t) (w : SpherePair) (hw : w ∉ patchToSphere c '' K) :
      patchLift c k t w = 0 ∧ patchLift c dk t w = 0 ∧ patchLift c r t w = 0 :=
    ⟨patchLift_off c (fun z hz => (hZero t ht z hz).1) hw,
      patchLift_off c (fun z hz => (hZero t ht z hz).2.1) hw,
      patchLift_off c (fun z hz => (hZero t ht z hz).2.2) hw⟩
  have hSmooth (t : ℝ) (ht : 0 < t) (v : F) :
      ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, F) ∞ (fun w : SpherePair => patchLift c k t w v) ∧
      ∀ y : Sphere,
        ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (fun x : Sphere => patchLift c k t (x,y) v) ∧
        tsupport (fun x : Sphere => patchLift c k t (x,y) v) ⊆
          {x : Sphere | (x,y) ∈ patchToSphere c '' K} := by
    have hZ (z : CoordPair) (hz : z ∉ K) := (hZero t ht z hz).1
    have hG := patchLift_joint_smooth c hK v (hk t ht v) hZ
    exact ⟨hG, patchLift_slice c hK hG hZ⟩
  refine ⟨hK.image (patchToSphere_continuous c),
    fun t w => ⟨patchLift_value c k t w, patchLift_value c dk t w, patchLift_value c r t w⟩,
    hOff, hSmooth, ?_, ?_⟩
  · intro t ht w v
    by_cases hw : w ∈ patchToSphere c '' K
    · obtain ⟨z, hz, rfl⟩ := hw
      simp only [patchLift_value]
      change P (sphereMap c z.1) (k t z v) = k t z v ∧
        k t z (P (sphereMap c z.2) v) = k t z v
      exact hProject t ht z v
    · rw [(hOff t ht w hw).1]
      simp only [zero_apply, map_zero, and_self]
  · intro t ht w v
    refine ⟨patchLift_time_deriv c (fun z => (hResidual t ht z v).1) w, ?_⟩
    by_cases hw : w ∈ patchToSphere c '' K
    · obtain ⟨z, hz, rfl⟩ := hw
      let f : Sphere → F := fun x => patchLift c k t (x, sphereMap c z.2) v
      have hf : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f :=
        ((hSmooth t ht v).2 (sphereMap c z.2)).1
      have hSquare := (hNative f hf).2 z.1 (hKO hz).1
      have hRead : (fun x : E4 => f (sphereMap c x)) = (fun x => k t (x,z.2) v) := by
        funext x
        exact congrArg (fun m : @Operator F _ _ => m v) (patchLift_value c k t (x,z.2))
      have hDk := congrArg (fun m : @Operator F _ _ => m v) (patchLift_value c dk t z)
      have hR := congrArg (fun m : @Operator F _ _ => m v) (patchLift_value c r t z)
      change patchLift c dk t (patchToSphere c z) v +
        Dnat (Dnat f) (sphereMap c z.1) = patchLift c r t (patchToSphere c z) v
      rw [hSquare, hRead, hDk, hR]
      exact (hResidual t ht z v).2
    · let f : Sphere → F := fun x => patchLift c k t (x,w.2) v
      have hf : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ f := ((hSmooth t ht v).2 w.2).1
      have hOut : w.1 ∉ tsupport f := fun h => hw (((hSmooth t ht v).2 w.2).2 h)
      have hDir := (hNative f hf).1 w.1 hOut
      change patchLift c dk t w v + Dnat (Dnat f) w.1 = patchLift c r t w v
      rw [hDir, (hOff t ht w hw).2.1, (hOff t ht w hw).2.2, add_zero]

end Square

run_cmd recordBoundary "GLOBAL_PROJECTED_PATCH_AND_NATIVE_SQUARE_WITH_ABSTRACT_TYPED_BOUNDARY"

private def physicalPatchClaim : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let readP := fun (f : S4 → Famb) (q : S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4 → Famb) (q : S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4 → Famb) (q : S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      let Z := E4 × E4
      let M := Famb →L[ℂ] Famb
      let I := (𝓡 4).prod (𝓡 4)
      let toSphere := fun (w : Z) => (p w.1, p w.2)
      let read := fun (q : S4) =>
        if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q
      ∀ (K : Set Z), IsCompact K → K ⊆ O ×ˢ O →
      ∀ (k dk r : ℝ → Z → M),
      (∀ (t : ℝ), 0 < t → ∀ v : Famb, ContDiff ℝ ∞ (fun w : Z => k t w v)) →
      (∀ (t : ℝ), 0 < t → ∀ w : Z, w ∉ K → k t w = 0 ∧ dk t w = 0 ∧ r t w = 0) →
      (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
        P (p w.1) (k t w v) = k t w v ∧ k t w (P (p w.2) v) = k t w v) →
      (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
        HasDerivAt (fun s : ℝ => k s w v) (dk t w v) t ∧
        dk t w v + Dp (Dp (fun x : E4 => k t (x, w.2) v)) w.1 = r t w v) →
      let lift := fun (a : ℝ → Z → M) (t : ℝ) (w : S4 × S4) => by
        classical
        exact if w.1 ∈ Set.range p ∧ w.2 ∈ Set.range p then
          a t (read w.1, read w.2) else 0
      let L := lift k
      let LD := lift dk
      let R := lift r
      let KG := toSphere '' K
      IsCompact KG ∧
      (∀ (t : ℝ) (w : Z), L t (toSphere w) = k t w ∧
        LD t (toSphere w) = dk t w ∧ R t (toSphere w) = r t w) ∧
      (∀ (t : ℝ), 0 < t → ∀ w : S4 × S4, w ∉ KG →
        L t w = 0 ∧ LD t w = 0 ∧ R t w = 0) ∧
      (∀ (t : ℝ), 0 < t → ∀ v : Famb,
        ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => L t w v) ∧
        ∀ y : S4,
          ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => L t (x,y) v) ∧
          tsupport (fun x : S4 => L t (x,y) v) ⊆ {x : S4 | (x,y) ∈ KG}) ∧
      (∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
        P w.1 (L t w v) = L t w v ∧ L t w (P w.2 v) = L t w v) ∧
      ∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
        HasDerivAt (fun s : ℝ => L s w v) (LD t w v) t ∧
        LD t w v + Dnat (Dnat (fun x : S4 => L t (x, w.2) v)) w.1 = R t w v

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem actual_compactly_supported_physical_heat_patch_has_the_same_global_native_residual :
    physicalPatchClaim.{u} := by
  unfold physicalPatchClaim
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c Uplus Uminus p O B C CM Pair Y gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp readP readM Dnat Z M I toSphere read
  run_tac do liftM (recordBoundary "LITERAL_NATIVE_BUNDLE_AND_BOTH_EXACT_DIRAC_LOCALS")
  have hNative : ∀ (f : S4 → Famb), ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ f →
      (∀ q : S4, q ∉ tsupport f → Dnat (Dnat f) q = 0) ∧
      (∀ x ∈ O, Dnat (Dnat f) (sphereMap c x) = Dp (Dp (fun y => f (sphereMap c y))) x) := by
    intro f hf
    have hActual :=
      @S4ProjectedNativeDiracChartCompatibility.same_native_projected_dirac_has_exact_two_chart_applications_for_all_smooth_columns.{u}
        E A hA hC hMetric n IP IM JP JM XiAmb P hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c
        Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue f hf
    exact ⟨fun q hq => (hActual.2.2.1 q hq).2, fun x hx => (hActual.2.2.2.2 x hx).2⟩
  run_tac do liftM (recordBoundary "PUBLISHED_B661_SAME_NATIVE_SQUARE")
  intro K hK hKO k dk r hk hZero hProject hResidual
  exact assemblePatch c O P Dp Dnat hNative K hK hKO k dk r hk hZero hProject hResidual

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4LiftPhysicalHeatPatch
