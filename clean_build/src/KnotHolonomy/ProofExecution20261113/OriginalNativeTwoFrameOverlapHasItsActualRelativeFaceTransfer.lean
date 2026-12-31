import KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer.OverlapSupport
import KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff Matrix.Norms.Elementwise Manifold BigOperators Bundle
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
universe u
local notation "E4" => Model 4
local notation "E3" => Model 3
local notation "I4" => 𝓘(ℝ, E4)
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer.OverlapSupport
open private originalInverseChart originalNativeFrameOpen_open originalNativeMatrixColumn_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private basis_ext from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

/-- Exactly the witness of the original weighted transfer theorem, not
another normalization of the rank-two relative form. -/
def nativeTwoFrameRelativeForm : RankForm → RankForm → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ :=
  Classical.choose the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values

def nativeTwoFrameRelativeRead (A B : RankForm) (χ : E4 → ℝ)
    (x : E4) (v : Fin 3 → E4) : ℝ :=
  χ x * ((nativeTwoFrameRelativeForm A B x v).re / (8 * Real.pi ^ 2))

def nativeTwoFrameFaceRead (A B : RankForm) (χ : E4 → ℝ)
    (src : E3 → E4) (z : E3) : ℝ :=
  nativeTwoFrameRelativeRead A B χ (src z)
    (fun i => fderiv ℝ src z (EuclideanSpace.single i (1 : ℝ)))

private theorem native_relative_first_jet_commutes_with_actual_open_equality
    {O : Set E4} (hO : IsOpen O) (A B A' B' : RankForm)
    (ha : ∀ i, EqOn (A i) (A' i) O) (hb : ∀ i, EqOn (B i) (B' i) O)
    (x : E4) (hx : x ∈ O) :
    nativeTwoFrameRelativeForm A B x = nativeTwoFrameRelativeForm A' B' x := by
  have hAd (i : Fin 4) : A i =ᶠ[𝓝 x] A' i := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact ha i hy
  have hBd (i : Fin 4) : B i =ᶠ[𝓝 x] B' i := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hb i hy
  have hDiff (i : Fin 4) : (fun y => A i y - B i y) =ᶠ[𝓝 x] fun y => A' i y - B' i y := by
    filter_upwards [hAd i,hBd i] with y ha' hb'
    rw [ha',hb']
  have hA' (i : Fin 4) := ha i hx
  have hB' (i : Fin 4) := hb i hx
  have hD' (i : Fin 4) := (hDiff i).fderiv_eq (𝕜 := ℝ)
  have hBd' (i : Fin 4) := (hBd i).fderiv_eq (𝕜 := ℝ)
  apply basis_ext
  intro i j k
  unfold nativeTwoFrameRelativeForm
  rw [(Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1,
    (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1]
  dsimp only
  simp only [hA',hB',hD',hBd']

theorem native_face_same_physical_point_gives_actual_transition
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (a b : ASDGeometry.Complement G)
    (src dst : E3 → E4) (ψ : E3 → E3) (U V : Set E3)
    (hDst : MapsTo dst V (originalNativeFrameOpen E b)) (hψ : MapsTo ψ U V)
    (hPhysical : EqOn (originalInverseChart a ∘ src) (originalInverseChart b ∘ dst ∘ ψ) U) :
    EqOn (originalTwoNativeFrameQ a b ∘ src) (dst ∘ ψ) U := by
  intro z hz
  have hp : originalInverseChart a (src z) = originalInverseChart b (dst (ψ z)) := hPhysical hz
  change (extChartAt I4 b) (originalInverseChart a (src z)) = dst (ψ z)
  rw [hp]
  exact (extChartAt I4 b).right_inv (hDst (hψ hz)).1

/-- All gauges used below are outputs. A face pair is required to have the
same physical point in the original punctured complement, not the same
postulated matrix read. Negative real face orientations are retained. -/
def ExpectedB2802OriginalNativeTwoFrameFace : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a b : ASDGeometry.Complement S.completion),
    let E := S.bundle
    let O := originalTwoNativeFrameOpen E a b
    let V := originalNativeFrameOpen E b
    let Q := originalTwoNativeFrameQ a b
    let g := originalTwoNativeFrameG E a b
    let h := originalTwoNativeFrameH E a b
    let A₀ := originalNativeMatrixColumn E A a
    let B₀ := originalNativeMatrixColumn E B a
    let A₁ := originalNativeMatrixColumn E A b
    let B₁ := originalNativeMatrixColumn E B b
    IsOpen O ∧ ContDiffOn ℝ ∞ Q O ∧ MapsTo Q O V ∧
    EqOn (originalInverseChart b ∘ Q) (originalInverseChart a) O ∧
    ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ h O ∧
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) ∧
    (∀ x ∈ O, ∀ i : Fin 4,
      A₀ i x = g x * originalTwoNativeFramePull a b A₁ i x * h x -
        fderiv ℝ g x (rbasis i) * h x ∧
      B₀ i x = g x * originalTwoNativeFramePull a b B₁ i x * h x -
        fderiv ℝ g x (rbasis i) * h x) ∧
    ∀ (χ : E4 → ℝ), ContDiffOn ℝ ∞ χ V →
      (∀ x ∈ O, ∀ v : Fin 3 → E4,
        nativeTwoFrameRelativeRead A₀ B₀ (χ ∘ Q) x v =
          nativeTwoFrameRelativeRead A₁ B₁ χ (Q x) (fun k => fderiv ℝ Q x (v k))) ∧
      ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
        IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
        ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
        EqOn (originalInverseChart a ∘ src) (originalInverseChart b ∘ dst ∘ ψ) U →
        let left := nativeTwoFrameFaceRead A₀ B₀ (χ ∘ Q) src
        let right := nativeTwoFrameFaceRead A₁ B₁ χ dst
        (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
        ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
          (sign = 1 ∨ sign = -1) →
          (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
          (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)

theorem the_same_original_native_two_frames_transfer_their_actual_relative_face :
    ExpectedB2802OriginalNativeTwoFrameFace.{u} := by
  classical
  intro K d ν omega S A B a b E O V Q g h A₀ B₀ A₁ B₁
  have hO : IsOpen O := original_two_frame_open E a b
  have hV : IsOpen V := originalNativeFrameOpen_open E b
  have hQ : ContDiffOn ℝ ∞ Q O := original_two_frame_q_smooth E a b
  have hMap : MapsTo Q O V := fun _ hz => (original_two_frame_q_maps E a b hz).1
  have hSame := original_two_frame_same_actual_point E a b
  obtain ⟨hg,hh⟩ := original_two_frame_g_and_h_smooth E a b
  have hi : ∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1 :=
    fun x _ => original_two_frame_inverse_rows E a b x
  have hA (x : E4) (hx : x ∈ O) (i : Fin 4) :=
    original_two_native_frames_connection_transform E A a b x hx i
  have hB (x : E4) (hx : x ∈ O) (i : Fin 4) :=
    original_two_native_frames_connection_transform E B a b x hx i
  refine ⟨hO,hQ,hMap,hSame,hg,hh,hi,fun x hx i => ⟨hA x hx i,hB x hx i⟩,?_⟩
  intro χ hχ
  have hAB (i : Fin 4) : ContDiffOn ℝ ∞ (A₁ i) V ∧ ContDiffOn ℝ ∞ (B₁ i) V :=
    ⟨originalNativeMatrixColumn_smooth E A b i,originalNativeMatrixColumn_smooth E B b i⟩
  have hT := (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).2
    O V Q A₁ B₁ g h χ hO hV hMap hQ hAB hg hh hi hχ
  let Tr := fun (F : RankForm) (i : Fin 4) (x : E4) =>
    g x * originalTwoNativeFramePull a b F i x * h x - fderiv ℝ g x (rbasis i) * h x
  have heA (i : Fin 4) : EqOn (A₀ i) (Tr A₁ i) O := fun x hx => hA x hx i
  have heB (i : Fin 4) : EqOn (B₀ i) (Tr B₁ i) O := fun x hx => hB x hx i
  have hEquality (x : E4) (hx : x ∈ O) :=
    native_relative_first_jet_commutes_with_actual_open_equality hO A₀ B₀ (Tr A₁) (Tr B₁) heA heB x hx
  have readEq (x : E4) (hx : x ∈ O) (v : Fin 3 → E4) :
      nativeTwoFrameRelativeRead A₀ B₀ (χ ∘ Q) x v =
      nativeTwoFrameRelativeRead (Tr A₁) (Tr B₁) (χ ∘ Q) x v := by
    unfold nativeTwoFrameRelativeRead
    rw [hEquality x hx]
  constructor
  · intro x hx v
    exact (readEq x hx v).trans (hT.2.1 x hx v)
  · intro U W src dst ψ hU hW hSrc hDst hψ hSrcSm hDstSm hψSm hPhys
    have hRelation := native_face_same_physical_point_gives_actual_transition E a b src dst ψ U W
      hDst hψ hPhys
    have hF := hT.2.2.2 U W src dst ψ hU hW hSrc hDst hψ hSrcSm hDstSm hψSm hRelation
    have hleft (z : E3) (hz : z ∈ U) :
        nativeTwoFrameFaceRead A₀ B₀ (χ ∘ Q) src z =
        nativeTwoFrameFaceRead (Tr A₁) (Tr B₁) (χ ∘ Q) src z :=
      readEq (src z) (hSrc hz) _
    dsimp only
    constructor
    · intro z hz
      rw [hleft z hz]
      exact hF.1 z hz
    · intro D sign hD hDU hIn hSign hOrient
      calc
        _ = ∫ z in D, nativeTwoFrameFaceRead (Tr A₁) (Tr B₁) (χ ∘ Q) src z :=
          setIntegral_congr_fun hD (fun z hz => hleft z (hDU hz))
        _ = _ := hF.2 D sign hD hDU hIn hSign hOrient

end KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
