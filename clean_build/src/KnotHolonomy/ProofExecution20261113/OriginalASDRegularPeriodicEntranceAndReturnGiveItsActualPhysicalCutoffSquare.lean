import KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeH2EntersTheSameAffinePeriodicJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1249:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6c3a21b1ee44_B1249_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

private abbrev V := Model 4
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w : V) (x : V) : F := fderiv ℝ f x w

private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem along_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) (w : V) :
    ContDiffOn ℝ ∞ (along f w) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem derivative_congr_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f g : V → F} (hEq : EqOn f g U) (w : V) :
    EqOn (along f w) (along g w) U := by
  intro z hz
  have hu : ∀ᶠ x in 𝓝 z, x ∈ U := hU.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hu.mono hEq
  exact congrArg (fun A : V →L[ℝ] F => A w) he.fderiv_eq

private theorem along_smul_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {chi : V → ℝ} {f : V → F} {z : V}
    (hc : DifferentiableAt ℝ chi z) (hf : DifferentiableAt ℝ f z) (w : V) :
    along (fun x => chi x • f x) w z = chi z • along f w z + along chi w z • f z := by
  change fderiv ℝ (chi • f) z w = _
  rw [fderiv_smul hc hf]
  simp [along]

private theorem along_add_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} {z : V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (w : V) :
    along (fun x => f x + g x) w z = along f w z + along g w z := by
  change fderiv ℝ (f + g) z w = _
  rw [fderiv_add hf hg]
  rfl

private def cutBy {F : Type*} [Zero F] [SMul ℝ F]
    (U : Set V) (chi : V → ℝ) (f : V → F) (z : V) : F :=
  @ite F (z ∈ U) (Classical.propDecidable _) (chi z • f z) 0

private theorem chi_zero_outside {U : Set V} {chi : V → ℝ}
    (hSub : tsupport chi ⊆ U) {z : V} (hz : z ∉ U) : chi z = 0 := by
  by_contra hn
  exact hz (hSub (subset_closure hn))

private theorem cutBy_eq_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {chi : V → ℝ} (hSub : tsupport chi ⊆ U) (f : V → F) :
    cutBy U chi f = fun z => chi z • f z := by
  funext z
  by_cases hz : z ∈ U
  · exact ite_eq_left hz
  · rw [cutBy, ite_eq_right hz, chi_zero_outside hSub hz, zero_smul]

private theorem cutBy_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (hSub : tsupport chi ⊆ U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (cutBy U chi f) := by
  rw [cutBy_eq_product hSub f]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hc.contDiffOn.smul hf).contDiffAt (hU.mem_nhds hx)
  · have hx' : x ∈ (tsupport chi)ᶜ := fun hn => hx (hSub hn)
    have hc' : IsClosed (tsupport chi) := isClosed_tsupport chi
    have hh : ∀ᶠ z in 𝓝 x, z ∈ (tsupport chi)ᶜ :=
      hc'.isOpen_compl.mem_nhds hx'
    have he : (fun z => chi z • f z) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      hh.mono fun z hz => by
        change chi z • f z = 0
        rw [chi_zero_outside (Subset.rfl : tsupport chi ⊆ tsupport chi) hz, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V => (0 : F)) x).congr_of_eventuallyEq he

private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh



private theorem along_product_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi)
    {f : V → F} (hf : ContDiffOn ℝ ∞ f U) {z : V} (hz : z ∈ U) (w v : V) :
    along (fun x => chi x • f x) w z = chi z • along f w z + along chi w z • f z ∧
      along (along (fun x => chi x • f x) v) w z =
        chi z • along (along f v) w z + along chi w z • along f v z +
        (along chi v z • along f w z + along (along chi v) w z • f z) := by
  have diff {x : V} (hx : x ∈ U) {g : V → F} (hg : ContDiffOn ℝ ∞ g U) :
      DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hFirst (a : V) : EqOn (along (fun x => chi x • f x) a)
      (fun x => chi x • along f a x + along chi a x • f x) U :=
    fun x hx => along_smul_at (hChi.differentiable (by simp) x) (diff hx hf) a
  have hLeft : ContDiffOn ℝ ∞ (fun x => chi x • along f v x) U :=
    hChi.contDiffOn.smul (along_smoothOn hU hf _)
  have hRight : ContDiffOn ℝ ∞ (fun x => along chi v x • f x) U :=
    (along_smooth hChi _).contDiffOn.smul hf
  refine ⟨hFirst w hz, (derivative_congr_on hU (hFirst v) w hz).trans ?_⟩
  exact (along_add_at (diff hz hLeft) (diff hz hRight) w).trans
    (congrArg₂ (· + ·)
      (along_smul_at (hChi.differentiable (by simp) z) (diff hz (along_smoothOn hU hf v)) w)
      (along_smul_at ((along_smooth hChi v).differentiable (by simp) z) (diff hz hf) w))

private theorem along_twice_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (w z : V) :
    along (along f z) w x = (fderiv ℝ (fderiv ℝ f) x w) z := by
  let ev := ContinuousLinearMap.apply ℝ F z
  have hs : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd := (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  exact congrArg (fun L : V →L[ℝ] F => L w) (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

private theorem basis_read_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (A : V →L[ℝ] F) (w : V) :
    (∑ i : Fin 4, (L.symm w).ofLp i • A (L (direction i))) = A w := by
  have h := full_cover_linear_map_basis_expansion (A.comp L.toContinuousLinearMap) (L.symm w)
  rw [show (A.comp L.toContinuousLinearMap) (L.symm w) = A w from
      congrArg A (L.apply_symm_apply w)] at h
  simpa only [axis_direction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h.symm

private theorem along_first_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (f : V → F) (w x : V) :
    (∑ i : Fin 4, (L.symm w).ofLp i • along f (L (direction i)) x) = along f w x :=
  basis_read_affine L (fderiv ℝ f x) w

private theorem along_second_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (L : V ≃L[ℝ] V) (w v : V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) •
      along (along f (L (direction j))) (L (direction i)) x) = along (along f v) w x := by
  let B := fderiv ℝ (fderiv ℝ f) x
  simp_rw [along_twice_local hU hf hx]
  change (∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) •
    B (L (direction i)) (L (direction j))) = B w v
  calc
    _ = ∑ i : Fin 4, (L.symm w).ofLp i • B (L (direction i)) v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← basis_read_affine L (B (L (direction i))) v, Finset.smul_sum]
      simp only [smul_smul]
    _ = _ := basis_read_affine L ((ContinuousLinearMap.apply ℝ F v).comp B) w

private theorem pull_actual_haar_slot {A F : Type*} [MeasurableSpace A]
    {μ : Measure A} {Q : Set V} {chart : A → V} (hQ : MeasurableSet Q)
    (hEmb : MeasurableEmbedding chart) {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (tau : V → A) (hLeft : ∀ z, tau (chart z) = z) [Zero F]
    {f : A → F} {g : V → F}
    (h : f =ᵐ[μ] (chart ⁻¹' Q).indicator (g ∘ chart)) :
    f ∘ tau =ᵐ[(volume : Measure V).restrict Q] g := by
  have hr : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), f z = (chart ⁻¹' Q).indicator (g ∘ chart) z :=
    ae_restrict_of_ae h
  have hp : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), (f ∘ tau) (chart z) = g (chart z) := by
    filter_upwards [hr, ae_restrict_mem (μ := μ) (hEmb.measurable hQ)] with z hz hmem
    change f (tau (chart z)) = g (chart z)
    rw [hLeft]
    exact hz.trans (Set.indicator_of_mem hmem _)
  have hh := (hEmb.ae_map_iff (p := fun x => (f ∘ tau) x = g x)).mpr hp
  rwa [hMp.map_eq, Measure.ae_ennreal_smul_measure_eq hm] at hh

run_cmd recordBoundary "AFFINE_DIRECTION_CANCELLATION_AND_ACTUAL_HAAR_RESTRICTION"

section Directions
variable {F C : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

private abbrev encode (ads : C ≃ₗᵢ[ℝ] F) : F →L[ℝ] C :=
  ads.symm.toLinearIsometry.toContinuousLinearMap

private abbrev decodeColor (ads : C ≃ₗᵢ[ℝ] F) : C →L[ℝ] F :=
  ads.toLinearIsometry.toContinuousLinearMap

private theorem decode_encode (ads : C ≃ₗᵢ[ℝ] F) (x : F) :
    decodeColor ads (encode ads x) = x := ads.apply_symm_apply x

private def squareCut (chi : V → ℝ) (f : V → F) : V → F :=
  fun x => (chi x)^2 • f x

private theorem squareCut_support {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ}
    (hChiQ : tsupport chi ⊆ Q) (f : V → F) :
    tsupport (squareCut chi f) ⊆ Q := by
  apply closure_minimal _ hQ.isClosed
  intro x hx
  by_contra h
  apply hx
  have hs : (chi x)^2 = 0 := by simp [chi_zero_outside hChiQ h]
  change (chi x)^2 • f x = 0
  exact hs ▸ zero_smul ℝ (f x)

private def affineFirst (L : V ≃L[ℝ] V) (d : Fin 4 → V → C) (x w : V) : C :=
  ∑ j : Fin 4, (L.symm w).ofLp j • d j x

private def affineSecond (L : V ≃L[ℝ] V) (t : Fin 4 → Fin 4 → V → C)
    (x w v : V) : C :=
  ∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) • t i j x

private def returned0 (out : C →L[ℝ] F) (chi : V → ℝ)
    (p : V → C) (x : V) : F :=
  out (chi x • p x)

private def returned1 (out : C →L[ℝ] F) (chi : V → ℝ) (L : V ≃L[ℝ] V)
    (p : V → C) (d : Fin 4 → V → C) (x w : V) : F :=
  out (chi x • affineFirst L d x w + along chi w x • p x)

private def returned2 (out : C →L[ℝ] F) (chi : V → ℝ) (L : V ≃L[ℝ] V)
    (p : V → C) (d : Fin 4 → V → C) (t : Fin 4 → Fin 4 → V → C)
    (x w v : V) : F :=
  out (chi x • affineSecond L t x w v +
    along chi w x • affineFirst L d x v +
    (along chi v x • affineFirst L d x w + along (along chi v) w x • p x))

private theorem inverse_affine_returned_jets
    {μ : Measure V} (ads : C ≃ₗᵢ[ℝ] F)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) (L : V ≃L[ℝ] V)
    (p : V → C) (d : Fin 4 → V → C) (t : Fin 4 → Fin 4 → V → C)
    {g : V → F} (hg : ContDiff ℝ ∞ g)
    (p0 : p =ᵐ[μ] encode ads ∘ g)
    (p1 : ∀ i, d i =ᵐ[μ] along (encode ads ∘ g) (L (direction i)))
    (p2 : ∀ i j, t i j =ᵐ[μ] along (along (encode ads ∘ g) (L (direction j))) (L (direction i))) :
    ∀ᵐ x ∂μ, returned0 (decodeColor ads) chi p x = chi x • g x ∧
      (∀ w, returned1 (decodeColor ads) chi L p d x w = along (fun y => chi y • g y) w x) ∧
      ∀ w v, returned2 (decodeColor ads) chi L p d t x w v =
        along (along (fun y => chi y • g y) v) w x := by
  let k := encode ads
  let o : C →L[ℝ] F := decodeColor ads
  let ψ := k ∘ g
  let prod := fun y => chi y • ψ y
  have hψ : ContDiff ℝ ∞ ψ := k.contDiff.comp hg
  have hProd : ContDiff ℝ ∞ prod := hChi.smul hψ
  have hEq : o ∘ prod = fun y => chi y • g y := funext (fun y => by
    change o (chi y • k (g y)) = chi y • g y
    rw [map_smul]
    exact congrArg (fun a : F => chi y • a) (decode_encode ads (g y)))
  have hDer (w : V) : along (o ∘ prod) w = o ∘ along prod w := by
    funext x
    change along (o ∘ prod) w x = o (along prod w x)
    exact along_linear (F := C) (G := F) (f := prod) hProd o w x
  have h1 : ∀ᵐ x ∂μ, ∀ i, d i x = along ψ (L (direction i)) x := ae_all_iff.mpr p1
  have h2 : ∀ᵐ x ∂μ, ∀ i j, t i j x = along (along ψ (L (direction j))) (L (direction i)) x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (p2 i))
  filter_upwards [p0,h1,h2] with x hx0 hx1 hx2
  have first (w : V) : affineFirst L d x w = along ψ w x := by
    unfold affineFirst
    simp only [hx1]
    exact along_first_expand L ψ w x
  have second (w v : V) : affineSecond L t x w v = along (along ψ v) w x := by
    unfold affineSecond
    simp only [hx2]
    exact along_second_expand isOpen_univ hψ.contDiffOn (Set.mem_univ x) L w v
  refine ⟨?_,?_,?_⟩
  · change o (chi x • p x) = chi x • g x
    exact (congrArg (fun c : C => o (chi x • c)) hx0).trans (congrFun hEq x)
  · intro w
    change o (chi x • affineFirst L d x w + along chi w x • p x) = _
    rw [first,hx0,← hEq]
    change o (chi x • along ψ w x + along chi w x • ψ x) = _
    rw [← (along_product_local isOpen_univ hChi hψ.contDiffOn (Set.mem_univ x) w w).1]
    exact (congrFun (hDer w) x).symm
  · intro w v
    change o (chi x • affineSecond L t x w v + along chi w x • affineFirst L d x v +
      (along chi v x • affineFirst L d x w + along (along chi v) w x • p x)) = _
    rw [second,first,first,hx0,← hEq,hDer v]
    change o (chi x • along (along ψ v) w x + along chi w x • along ψ v x +
      (along chi v x • along ψ w x + along (along chi v) w x • ψ x)) =
      along (o ∘ along prod v) w x
    have hTwice : along (o ∘ along prod v) w x = o (along (along prod v) w x) :=
      along_linear (F := C) (G := F) (f := along prod v) (along_smooth hProd v) o w x
    rw [hTwice]
    apply congrArg o
    rw [(along_product_local isOpen_univ hChi hψ.contDiffOn (Set.mem_univ x) w v).2]

private def input0 (ads : C ≃ₗᵢ[ℝ] F) (chi : V → ℝ)
    (v0 : V → F) (x : V) : C :=
  ads.symm (chi x • v0 x)

private def sampleFirst (v1 : Fin 4 → V → F) (x w : V) : F :=
  ∑ i : Fin 4, w.ofLp i • v1 i x

private def sampleSecond (v2 : Fin 4 → Fin 4 → V → F) (x w v : V) : F :=
  ∑ i : Fin 4, ∑ j : Fin 4, (w.ofLp i * v.ofLp j) • v2 i j x

private def input1 (ads : C ≃ₗᵢ[ℝ] F) (chi : V → ℝ)
    (v0 : V → F) (v1 : Fin 4 → V → F) (x w : V) : C :=
  ads.symm (chi x • sampleFirst v1 x w + along chi w x • v0 x)

private def input2 (ads : C ≃ₗᵢ[ℝ] F) (chi : V → ℝ)
    (v0 : V → F) (v1 : Fin 4 → V → F) (v2 : Fin 4 → Fin 4 → V → F)
    (x w v : V) : C :=
  ads.symm (chi x • sampleSecond v2 x w v + along chi w x • sampleFirst v1 x v +
    (along chi v x • sampleFirst v1 x w + along (along chi v) w x • v0 x))

private theorem ingress_cut_reads
    {Q U : Set V} (hQ : MeasurableSet Q) (hQU : Q ⊆ U) (hU : IsOpen U)
    (ads : C ≃ₗᵢ[ℝ] F)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) (hSupp : tsupport chi ⊆ U)
    {a : V → F} (ha : ContDiffOn ℝ ∞ a U)
    {v0 : V → F} {v1 : Fin 4 → V → F} {v2 : Fin 4 → Fin 4 → V → F}
    (h0 : v0 =ᵐ[(volume : Measure V).restrict Q] a)
    (h1 : ∀ i, v1 i =ᵐ[(volume : Measure V).restrict Q] along a (direction i))
    (h2 : ∀ i j, v2 i j =ᵐ[(volume : Measure V).restrict Q] along (along a (direction j)) (direction i)) :
    let p := encode ads ∘ cutBy U chi a
    let μ := (volume : Measure V).restrict Q
    input0 ads chi v0 =ᵐ[μ] p ∧
    (∀ w, (fun x => input1 ads chi v0 v1 x w) =ᵐ[μ] along p w) ∧
    ∀ w v, (fun x => input2 ads chi v0 v1 v2 x w v) =ᵐ[μ] along (along p v) w := by
  let cut := cutBy U chi a
  let μ := (volume : Measure V).restrict Q
  let k := encode ads
  have he : cut = fun x => chi x • a x := cutBy_eq_product hSupp a
  have hc : ContDiff ℝ ∞ cut := cutBy_smooth hU hChi hSupp ha
  have hm : ∀ᵐ x ∂μ, x ∈ U :=
    (ae_restrict_mem (μ := (volume : Measure V)) hQ).mono hQU
  have first (x w : V) (hx : ∀ i, v1 i x = along a (direction i) x) :
      sampleFirst v1 x w = along a w x := by
    unfold sampleFirst
    simp only [hx]
    exact along_first_expand (ContinuousLinearEquiv.refl ℝ V) a w x
  have second (x w v : V) (hxu : x ∈ U)
      (hx : ∀ i j, v2 i j x = along (along a (direction j)) (direction i) x) :
      sampleSecond v2 x w v = along (along a v) w x := by
    unfold sampleSecond
    simp only [hx]
    exact along_second_expand hU ha hxu (ContinuousLinearEquiv.refl ℝ V) w v
  have hav1 : ∀ᵐ x ∂μ, ∀ i, v1 i x = along a (direction i) x := ae_all_iff.mpr h1
  have hav2 : ∀ᵐ x ∂μ, ∀ i j, v2 i j x = along (along a (direction j)) (direction i) x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (h2 i))
  refine ⟨?_,?_,?_⟩
  · refine h0.mono fun x hx => ?_
    change ads.symm (chi x • v0 x) = ads.symm (cut x)
    rw [congrFun he x, hx]
  · intro w
    filter_upwards [h0,hav1,hm] with x hx0 hx1 hxu
    change input1 ads chi v0 v1 x w = along (k ∘ cut) w x
    rw [along_linear hc k w x, he, (along_product_local hU hChi ha hxu w w).1]
    simp only [input1, hx0, first x w hx1]
    rfl
  · intro w v
    filter_upwards [h0,hav1,hav2,hm] with x hx0 hx1 hx2 hxu
    have hd : along (k ∘ cut) v = k ∘ along cut v := funext (along_linear hc k v)
    change input2 ads chi v0 v1 v2 x w v = along (along (k ∘ cut) v) w x
    rw [hd, along_linear (along_smooth hc v) k w x, he,
      (along_product_local hU hChi ha hxu w v).2]
    simp only [input2, hx0, first x w hx1, first x v hx1, second x w v hxu hx2]
    rfl

end Directions

run_cmd recordBoundary "TWO_CUTOFF_PRODUCTS_ON_THE_SAME_MEASURED_DIRECTIONAL_JETS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_regular_periodic_entrance_and_return_compose_to_the_literal_cutoff_square :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let fromLocal := fun (f : V → W0) (q : P) =>
      @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
        (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let muHaar := (volume : Measure V).restrict Q;
      let Pq := c.source ∩ c ⁻¹' Q;
      let L := Lp W0 2 muHaar;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Jnative := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      let Local := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      let Good := fun f : V → W0 => ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q;
      let JetRel := fun (f : V → W0) (y : Local) =>
        (fun z : V => y.1 z) =ᵐ[muHaar] f ∧
        (∀ i, (fun z : V => y.2.1 i z) =ᵐ[muHaar] fun z => fderiv ℝ f z (dir i)) ∧
        (∀ i j, (fun z : V => y.2.2 i j z) =ᵐ[muHaar]
          fun z => fderiv ℝ (fun x => fderiv ℝ f x (dir j)) z (dir i));
      let Z := (Submodule.span ℝ {y : Local | ∃ f, Good f ∧ JetRel f y}).topologicalClosure;
      ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
        ∃ OrdRead : X →L[ℝ] Local,
          (∀ (s : Core) (x : X), x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 s →
            let f0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
              (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref s.val.val s.val.property.1 0);
            (fun z : V => (OrdRead x).1 z) =ᵐ[muHaar] f0 ∧
            (∀ i, (fun z : V => (OrdRead x).2.1 i z) =ᵐ[muHaar] fun z => fderiv ℝ f0 z (dir i)) ∧
            ∀ i j, (fun z : V => (OrdRead x).2.2 i j z) =ᵐ[muHaar]
              fun z => fderiv ℝ (fun y => fderiv ℝ f0 y (dir j)) z (dir i)) ∧
          ∀ r : ℕ,
          let A := EuclideanSpace ℝ (Fin r);
          letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
          let Tor := UnitAddTorus (Fin 4);
          let muT := (volume : Measure Tor);
          let H := Lp A 2 muT;
          let LC := Lp ℂ 2 muT;
          let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
          let coeff := fun k : Fin r =>
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
          let q := fun m : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (m i : ℝ)^2;
          let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
            (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
          let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
          ∀ (ads : A ≃ₗᵢ[ℝ] W0) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
            let coord := fun x : Model 4 => x0 + Laff x;
            let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
            0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
            Q ⊆ coord '' box →
            let chart := coord ∘ physRead;
            let chartInv := fun x : V => fun i : Fin 4 =>
              ((((Laff.symm (x - x0)).ofLp i) / (2 * Real.pi) : ℝ) : UnitAddCircle);
            ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
            ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
              (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
              (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
                (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
              (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
                (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
              let dχ := fun x (u : V) => fderiv ℝ χ x u;
              let ddχ := fun x (u v : V) => fderiv ℝ (fun y => dχ y v) x u;
              let c0 := fun (f : H) (x : V) => ads (J0 f (chartInv x));
              let c1 := fun (f : H) (x u : V) =>
                ads (∑ i : Fin 4, (Laff.symm u).ofLp i • D i f (chartInv x));
              let c2 := fun (f : H) (x u v : V) =>
                ads (∑ i : Fin 4, ∑ j : Fin 4,
                  ((Laff.symm u).ofLp i * (Laff.symm v).ofLp j) • T i j f (chartInv x));
              (∀ x : V, x ∈ Q → chart (chartInv x) = x) ∧
              ∃ (jetRead : H →L[ℝ] Z) (R : Z →L[ℝ] Jnative),
                (∀ f : H, (fun x : V => (jetRead f).val.1 x) =ᵐ[muHaar] fun x => χ x • c0 f x) ∧
                (∀ (f : H) (i : Fin 4), (fun x : V => (jetRead f).val.2.1 i x) =ᵐ[muHaar]
                  fun x => χ x • c1 f x (dir i) + dχ x (dir i) • c0 f x) ∧
                (∀ (f : H) (i j : Fin 4), (fun x : V => (jetRead f).val.2.2 i j x) =ᵐ[muHaar]
                  fun x => χ x • c2 f x (dir i) (dir j) +
                    dχ x (dir i) • c1 f x (dir j) +
                    (dχ x (dir j) • c1 f x (dir i) + ddχ x (dir i) (dir j) • c0 f x)) ∧
                (∀ (y : Z) (f : V → W0), Good f → JetRel f y.val →
                  ∃ x : Core, (∀ p v, x.val.val p v = fromLocal f p) ∧
                    R y = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 x) ∧
                ∃ Rnative : H →L[ℝ] Jnative,
                  Rnative = R.comp jetRead ∧
                  (∀ f : H, Rnative f ∈ Xnative) ∧
                  (∀ (f : H) (k : Fin 3),
                    (fun p : P => Rnative f k p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0) ∧
                  let preQ := chart ⁻¹' Q;

              let v0 := fun (x : X) (y : V) => (OrdRead x).1 y;
                  let v1 := fun (x : X) (y u : V) =>
                    ∑ i : Fin 4, u.ofLp i • (OrdRead x).2.1 i y;
                  let v2 := fun (x : X) (y u v : V) =>
                    ∑ i : Fin 4, ∑ j : Fin 4, (u.ofLp i * v.ofLp j) • (OrdRead x).2.2 i j y;
                  let u0 := fun x y => ads.symm (χ y • v0 x y);
                  let u1 := fun x y u => ads.symm (χ y • v1 x y u + dχ y u • v0 x y);
                  let u2 := fun x y u v => ads.symm
                    (χ y • v2 x y u v + dχ y u • v1 x y v + (dχ y v • v1 x y u + ddχ y u v • v0 x y));
                  ∃ In : X →L[ℝ] H,
                    (∀ x : X,
                      (fun z : Tor => J0 (In x) z) =ᵐ[muT] preQ.indicator (fun z => u0 x (chart z)) ∧
                      (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                        preQ.indicator (fun z => u1 x (chart z) (Laff (dir i)))) ∧
                      ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                        preQ.indicator (fun z => u2 x (chart z) (Laff (dir i)) (Laff (dir j)))) ∧
              let χphys := fun p : P =>
                @ite ℝ (p ∈ c.source ∧ p ∈ tr.baseSet) (Classical.propDecidable _) (χ (c p)) 0;
              ∃ Cut : X →L[ℝ] X,
                (∀ x : X, (Cut x).val = Rnative (In x)) ∧
                ∀ (s : Core) (x : X),
                  x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 s →
                  ∃ sχ : Core,
                    (∀ p v, sχ.val.val p v = (χphys p)^2 • s.val.val p v) ∧
                    (Cut x).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 sχ


:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hw hwPos hAdj hTan a Vphys c tr U I0 W0 bF decode fromLocal Q hQ hQU
    μQ Pq L dir Core Native Xnative Local Good JetRel Z X hX
  obtain ⟨OrdRead, hOrd, hPickIn⟩ :=
    OriginalASDRegularNativeH2EntersTheSameAffinePeriodicJetGraph.the_same_regular_native_H2_enters_the_literal_affine_periodic_jet_graph
      S hGeom hw hwPos a Q hQ hQU X hX
  obtain ⟨hU, _, _, _, _, _, _, _, _, _, hJets, _⟩ :=
    OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets
      S hGeom hw hwPos a
  refine ⟨OrdRead, hOrd, ?_⟩
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro r ads x0 Laff hjac hvol hBox chi hChi hChiQ J0 D T hJ hD hT
  obtain ⟨hRight, jetRead, R, hR0, hR1, hR2, hCore, Rnative, hR, hImg, hSupport⟩ :=
    OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff.the_same_regular_periodic_H2_solution_returns_through_its_actual_compact_cutoff
      S hGeom hAdj hTan a Q hQ hQU r ads x0 Laff hjac hvol hBox chi hChi hChiQ J0 D T hJ hD hT
  obtain ⟨In, hIn⟩ := hPickIn r ads x0 Laff hjac hvol hBox chi hChi hChiQ J0 D T hJ hD hT
  refine ⟨hRight, jetRead, R, hR0, hR1, hR2, hCore, Rnative, hR, hImg, hSupport, In, hIn, ?_⟩
  run_tac liftM (recordBoundary "ACTUAL_B1242_B1245_CHOSEN_MAPS_AND_ALL_EXACT_OUTPUTS")
  let C := EuclideanSpace ℝ (Fin r)
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let coord (x : V) := x0 + Laff x
  let chart : Tor → V := coord ∘ fun z => WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let tau (x : V) : Tor := fun i => (((Laff.symm (x - x0)).ofLp i / (2 * Real.pi) : ℝ))
  let mass := ((2 * Real.pi)^4)⁻¹ * |LinearMap.det Laff.toLinearEquiv.toLinearMap|⁻¹
  have hQbox : Q ⊆ coord '' {y : V | ∀ i : Fin 4, y.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hBox hx
    exact ⟨y, fun i => ⟨(hy i).1,(hy i).2.le⟩, rfl⟩
  obtain ⟨hemb, hmp, hleft, _, _⟩ :=
    actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      C x0 Laff hjac hvol Q hQ hQbox
  have hEmb : MeasurableEmbedding chart := hemb
  have hMp : MeasurePreserving chart (μT.restrict (chart ⁻¹' Q)) (ENNReal.ofReal mass • μQ) := hmp
  have hLeft (z : Tor) : tau (chart z) = z := hleft z
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  let Cut : X →L[ℝ] X := (Rnative.comp In).codRestrict X (fun x => by
    change Rnative (In x) ∈ (X : Set Native)
    rw [hX]
    exact hImg (In x))
  refine ⟨Cut, fun _ => rfl, ?_⟩
  intro s x hx
  let f0 : V → W0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref s.val.val s.val.property.1 0)
  have hf0 : ContDiffOn ℝ ∞ f0 U := (hJets s.val.val s.val.property.1).1
  have hChiU : tsupport chi ⊆ U := hChiQ.trans hQU
  let firstCut := cutBy U chi f0
  let square := squareCut chi f0
  have hFirst : ContDiff ℝ ∞ firstCut := cutBy_smooth hU hChi hChiU hf0
  have hMultiply : (fun z => chi z • firstCut z) = square := by
    funext z
    change chi z • cutBy U chi f0 z = (chi z)^2 • f0 z
    rw [congrFun (cutBy_eq_product hChiU f0) z, smul_smul, pow_two]
  have hSquare : ContDiff ℝ ∞ square := by
    rw [← hMultiply]
    exact hChi.smul hFirst
  have hGood : Good square := ⟨hSquare, squareCut_support hQ hChiQ f0⟩
  let v0 : V → W0 := fun z => (OrdRead x).1 z
  let v1 : Fin 4 → V → W0 := fun i z => (OrdRead x).2.1 i z
  let v2 : Fin 4 → Fin 4 → V → W0 := fun i j z => (OrdRead x).2.2 i j z
  have ho := hOrd s x hx
  have hEnterCore := ingress_cut_reads hQ.measurableSet hQU hU ads hChi hChiU hf0
    (v0 := v0) (v1 := v1) (v2 := v2) ho.1 ho.2.1 ho.2.2
  let p0 : V → C := (fun t : Tor => J0 (In x) t) ∘ tau
  let p1 (i : Fin 4) : V → C := (fun t : Tor => D i (In x) t) ∘ tau
  let p2 (i j : Fin 4) : V → C := (fun t : Tor => T i j (In x) t) ∘ tau
  have hp0 : p0 =ᵐ[μQ] input0 ads chi v0 :=
    pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft (hIn x).1
  have hp1 (i : Fin 4) : p1 i =ᵐ[μQ] fun z => input1 ads chi v0 v1 z (Laff (direction i)) :=
    pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft
      ((hIn x).2.1 i)
  have hp2 (i j : Fin 4) : p2 i j =ᵐ[μQ]
      fun z => input2 ads chi v0 v1 v2 z (Laff (direction i)) (Laff (direction j)) :=
    pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft
      ((hIn x).2.2 i j)
  let out := decodeColor ads
  have hRealJets : ∀ᵐ z ∂μQ,
      returned0 out chi p0 z = square z ∧
      (∀ w, returned1 out chi Laff p0 p1 z w = along square w z) ∧
      ∀ w v, returned2 out chi Laff p0 p1 p2 z w v = along (along square v) w z := by
    rw [← hMultiply]
    exact inverse_affine_returned_jets ads hChi Laff p0 p1 p2 hFirst
      (hp0.trans hEnterCore.1)
      (fun i => (hp1 i).trans (hEnterCore.2.1 _))
      (fun i j => (hp2 i j).trans (hEnterCore.2.2 _ _))
  run_tac liftM (recordBoundary "EXACT_AFFINE_INVERSES_AND_TWO_CUTOFF_PRODUCT_JETS_ON_SAME_Q")
  have hRet0 : (fun z => (jetRead (In x)).val.1 z) =ᵐ[μQ] returned0 out chi p0 :=
    (hR0 (In x)).trans <| Filter.Eventually.of_forall fun z => by
      change chi z • out (p0 z) = out (chi z • p0 z)
      rw [map_smul]
  have hRet1 (i : Fin 4) :
      (fun z => (jetRead (In x)).val.2.1 i z) =ᵐ[μQ]
        fun z => returned1 out chi Laff p0 p1 z (direction i) :=
    (hR1 (In x) i).trans <| Filter.Eventually.of_forall fun z => by
      change chi z • out (affineFirst Laff p1 z (direction i)) +
        along chi (direction i) z • out (p0 z) = returned1 out chi Laff p0 p1 z (direction i)
      simp only [returned1, map_add, map_smul]
  have hRet2 (i j : Fin 4) :
      (fun z => (jetRead (In x)).val.2.2 i j z) =ᵐ[μQ]
        fun z => returned2 out chi Laff p0 p1 p2 z (direction i) (direction j) :=
    (hR2 (In x) i j).trans <| Filter.Eventually.of_forall fun z => by
      change chi z • out (affineSecond Laff p2 z (direction i) (direction j)) +
        along chi (direction i) z • out (affineFirst Laff p1 z (direction j)) +
        (along chi (direction j) z • out (affineFirst Laff p1 z (direction i)) +
          along (along chi (direction j)) (direction i) z • out (p0 z)) =
        returned2 out chi Laff p0 p1 p2 z (direction i) (direction j)
      simp only [returned2, map_add, map_smul]
  have hRel : JetRel square (jetRead (In x)).val :=
    ⟨hRet0.trans (hRealJets.mono fun _ hz => hz.1),
      fun i => (hRet1 i).trans (hRealJets.mono fun _ hz => hz.2.1 (direction i)),
      fun i j => (hRet2 i j).trans (hRealJets.mono fun _ hz => hz.2.2 (direction i) (direction j))⟩
  obtain ⟨sχ, hsχ, hJet⟩ := hCore (jetRead (In x)) square hGood hRel
  run_tac liftM (recordBoundary "ACTUAL_B1245_CORE_RETURN_FOR_LITERAL_CHI_SQUARE")
  refine ⟨sχ, ?_, ?_⟩
  · intro p v
    rw [hsχ]
    let chiPhys (p : P) : ℝ :=
      @ite ℝ (p ∈ c.source ∧ p ∈ tr.baseSet) (Classical.propDecidable _) (chi (c p)) 0
    change fromLocal square p = (chiPhys p)^2 • s.val.val p v
    by_cases hp : p ∈ c.source ∧ p ∈ tr.baseSet
    · have hpChi : chiPhys p = chi (c p) := ite_eq_left hp
      have hpLocal : fromLocal square p = tr.symmL ℝ p (decode (square (c p))) := ite_eq_left hp
      rw [hpChi, hpLocal]
      have hF0 : f0 = AdjointTensorChartReadout.localReadout E J (p := 0) g a bF s.val.val := by
        dsimp only [f0]
        rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      let reading (j : Fin ASDDomains.coefficientDimension) (q : P)
          (w : Fin 0 → TangentSpace (𝓡 4) q) : ℝ :=
        inner ℝ (tr.continuousLinearMapAt ℝ q (s.val.val q w)) (bF j)
      have hCoeff (j : Fin ASDDomains.coefficientDimension) :
          f0 (c p) ((fun i : Fin 0 => Fin.elim0 i), j) = reading j p v := by
        have hBefore :
            f0 (c p) ((fun i : Fin 0 => Fin.elim0 i), j) =
              reading j (c.symm (c p)) (fun i => Fin.elim0 i) := by
          rw [hF0, AdjointTensorChartReadout.localReadout_full_value]
          change reading j (c.symm (c p)) _ = reading j (c.symm (c p)) (fun i => Fin.elim0 i)
          exact congrArg (reading j (c.symm (c p))) (Subsingleton.elim _ _)
        exact hBefore.trans ((congrArg (fun q => reading j q (fun i => Fin.elim0 i))
          (c.left_inv hp.1)).trans (congrArg (reading j p) (Subsingleton.elim _ _)))
      let aVal := tr.continuousLinearMapAt ℝ p (s.val.val p v)
      have hDecode : decode (f0 (c p)) = aVal := by
        change (∑ j : Fin ASDDomains.coefficientDimension,
          f0 (c p) ((fun i : Fin 0 => Fin.elim0 i),j) • bF j) = aVal
        calc
          _ = ∑ j : Fin ASDDomains.coefficientDimension, inner ℝ (bF j) aVal • bF j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hCoeff]
            change inner ℝ aVal (bF j) • bF j = inner ℝ (bF j) aVal • bF j
            exact congrArg (fun q : ℝ => q • bF j) (real_inner_comm (bF j) aVal)
          _ = _ := bF.sum_repr' aVal
      have hScale (k : ℝ) (y : W0) : decode (k • y) = k • decode y := by
        change (∑ j : Fin ASDDomains.coefficientDimension,
          (k * y ((fun i : Fin 0 => Fin.elim0 i),j)) • bF j) =
          k • ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j
        rw [Finset.smul_sum]
        simp only [smul_smul]
      change tr.symmL ℝ p (decode ((chi (c p))^2 • f0 (c p))) =
        (chi (c p))^2 • s.val.val p v
      rw [hScale, hDecode, map_smul]
      change (chi (c p))^2 • tr.symmL ℝ p (tr.continuousLinearMapAt ℝ p (s.val.val p v)) = _
      rw [tr.symmL_continuousLinearMapAt hp.2]
    · have hpChi : chiPhys p = 0 := ite_eq_right hp
      have hpLocal : fromLocal square p = 0 := ite_eq_right hp
      rw [hpChi, hpLocal]
      simp
  · change Rnative (In x) = _
    rw [hR]
    exact hJet
  run_tac liftM (recordBoundary "EXACT_POINTWISE_PHYSICAL_CUTOFF_SQUARED_AND_NATIVE_COMPOSITE")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare
