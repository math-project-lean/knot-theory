import Retained1103ActualInjectivePatchCP1196
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Gram1097ConjugationV5

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open GG08Reentry1038

open GG08Reentry1033 GG08Reentry1038

private theorem retained1103_cp1196_internal_extcoord_inverse_chain
    {N : Type*} [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N]
    (H : E4 → N) (a : N) (U : Set E4) (oU : IsOpen U)
    (smoothH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H U) (t : E4)
    (ht : t ∈ U ∩ H ⁻¹' (extChartAt (𝓡 4) a).source) :
    let e := extChartAt (𝓡 4) a
    let φ : E4 → E4 := e ∘ H
    mfderiv (𝓡 4) (𝓡 4) H t =
      (mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)).comp (fderiv ℝ φ t) := by
  intro e φ
  let V : Set E4 := U ∩ H ⁻¹' e.source
  have oV : IsOpen V := smoothH.continuousOn.isOpen_inter_preimage oU (isOpen_extChartAt_source a)
  have hdH : MDifferentiableAt (𝓡 4) (𝓡 4) H t :=
    (smoothH.contMDiffAt (oU.mem_nhds ht.1)).mdifferentiableAt (by simp)
  have smoothE : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source := by
    change ContMDiffOn (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) a) (extChartAt (𝓡 4) a).source
    simp only [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  have hdE : MDifferentiableAt (𝓡 4) (𝓡 4) e (H t) :=
    (smoothE.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds ht.2)).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ t := hdE.comp t hdH
  have htT : φ t ∈ e.target := e.map_source ht.2
  have smoothInv : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm a
  have hdInv : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm (φ t) :=
    (smoothInv.contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds htT)).mdifferentiableAt (by simp)
  have germ : H =ᶠ[𝓝 t] e.symm ∘ φ := by
    filter_upwards [oV.mem_nhds ht] with y hy
    exact (e.left_inv hy.2).symm
  have hg : mfderiv (𝓡 4) (𝓡 4) H t =
      mfderiv (𝓡 4) (𝓡 4) (e.symm ∘ φ) t := germ.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hc : mfderiv (𝓡 4) (𝓡 4) (e.symm ∘ φ) t =
      (mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)).comp (mfderiv (𝓡 4) (𝓡 4) φ t) :=
    mfderiv_comp t hdInv hdφ
  have hf : mfderiv (𝓡 4) (𝓡 4) φ t = fderiv ℝ φ t := mfderiv_eq_fderiv
  exact hg.trans (hc.trans (congrArg (fun K => (mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)).comp K) hf))


private theorem retained1103_cp1196_internal_original_two_slots (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∀ (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion)),
      ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX →
      ∀ (L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
          (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞)
        (U : Set E4), IsOpen U → U ⊆ L.source → U ⊆ (D.charts.chart i).domain →
        (∀ t ∈ U, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
          (D.charts.chart i).projection t) →
        ∀ t ∈ U, ∀ u v : E4,
          let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
          M.metric.tensor i t u v =
            S.metricData.metric.tensor (H t)
              (mfderiv (𝓡 4) (𝓡 4) H t u) (mfderiv (𝓡 4) (𝓡 4) H t v) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  intro _ambientCharts _ambientManifold _filledCharts _filledManifold gX res L U oU hLs hdom post t ht u v H
  let I := retainedOriginalComplementInclusion x d S.completion D.charts.beta
  let R := actualRetainedOriginalPoint x d n S D.charts.beta
  have reg : (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion :=
    (post t ht) ▸ (I (L t)).property
  obtain ⟨P, htP, hP⟩ := D.charts.regular_Xreg i t (hdom ht) reg
  have eqg : (P : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 t] I ∘ L := by
    filter_upwards [oU.mem_nhds ht, P.open_source.mem_nhds htP] with w hw hwP
    exact Subtype.ext ((hP w hwP (hdom hw)).trans (post w hw).symm)
  have hL : MDifferentiableAt (𝓡 4) (𝓡 4) L t :=
    (L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds (hLs ht))).mdifferentiableAt (by simp)
  let C := retainedPieceDiffeomorph x d S.completion D.charts.beta (L t)
  have ci : (C : retainedOriginalComplementOpen x d S.completion D.charts.beta →
      ActualTwoCapComplement x d S.completion) = I :=
    funext (retainedPieceDiffeomorph_apply x d S.completion D.charts.beta (L t))
  have hI : MDifferentiableAt (𝓡 4) (𝓡 4) I (L t) := by
    rw [← ci]
    exact (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds
      (retainedPieceDiffeomorph_mem_source x d S.completion D.charts.beta (L t) (L t)))).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt (𝓡 4) (𝓡 4) R (L t) :=
    (actualRetainedOriginalPoint_smooth x d n S D.charts.beta).contMDiffAt.mdifferentiableAt (by simp)
  have slotP := selected1038_retained_dictionary x d n S hn hS g D i p bp hi t (hdom ht) reg
    gX res P htP hP u v
  have der := eqg.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have chainI := mfderiv_comp t hI hL
  have chainR : mfderiv (𝓡 4) (𝓡 4) H t =
      (mfderiv (𝓡 4) (𝓡 4) R (L t)).comp (mfderiv (𝓡 4) (𝓡 4) L t) :=
    mfderiv_comp t hR hL
  let DL : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) L t
  let DI : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) I (L t)
  let DR : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) R (L t)
  have hp : P t = I (L t) := eqg.self_of_nhds
  have dP : (mfderiv (𝓡 4) (𝓡 4) P t : E4 →L[ℝ] E4) =
      mfderiv (𝓡 4) (𝓡 4) (I ∘ L) t := by
    exact der
  have dPI : (mfderiv (𝓡 4) (𝓡 4) P t : E4 →L[ℝ] E4) = DI.comp DL :=
    dP.trans chainI
  have dHR : (mfderiv (𝓡 4) (𝓡 4) H t : E4 →L[ℝ] E4) = DR.comp DL := chainR
  calc
    M.metric.tensor i t u v = GG08Reentry1034.selected1034Tensor x d n S hn g D i t u v := by
      rw [M.actualTensor]
      rfl
    _ = gX.tensor (P t) (mfderiv (𝓡 4) (𝓡 4) P t u) (mfderiv (𝓡 4) (𝓡 4) P t v) :=
      slotP.symm
    _ = gX.tensor (I (L t)) (DI (DL u)) (DI (DL v)) :=
      (congrArg (fun A : E4 →L[ℝ] E4 => gX.tensor (P t) (A u) (A v)) dPI).trans
        (congrArg (fun y : ActualTwoCapComplement x d S.completion =>
          gX.tensor y (DI (DL u)) (DI (DL v))) hp)
    _ = S.metricData.metric.tensor (H t) (DR (DL u)) (DR (DL v)) :=
      retained1033_same_gX_two_slots x d n S hn D.charts.beta g gX res (L t) (DL u) (DL v)
    _ = S.metricData.metric.tensor (H t) (mfderiv (𝓡 4) (𝓡 4) H t u)
        (mfderiv (𝓡 4) (𝓡 4) H t v) :=
      (congrArg (fun A : E4 →L[ℝ] E4 => S.metricData.metric.tensor (H t) (A u) (A v)) dHR).symm




/-- The Gram determinant algebra needs no inverse, keeping the same lift. -/
private theorem retained1103_cp1196_actual_physical_linear_gram_det (M:(Model 4)→L[ℝ](Model 4)→L[ℝ]ℝ) (r:(Model 4)→L[ℝ](Model 4)):
 (Matrix.det (fun i j:Fin 4=>M (r (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (r (EuclideanSpace.basisFun (Fin 4) ℝ j))))=
 r.toLinearMap.det^2 * Matrix.det (fun i j:Fin 4=>M
  (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=by
 let b:=(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
 have eq:=LinearMap.BilinForm.toMatrix_comp b b M.toBilinForm r.toLinearMap r.toLinearMap
 have h:=congrArg Matrix.det eq
 rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix] at h
 have left:(LinearMap.BilinForm.toMatrix b) (M.toBilinForm.comp r.toLinearMap r.toLinearMap)=
   (fun i j:Fin 4=>M (r (b i)) (r (b j))):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 have right:(LinearMap.BilinForm.toMatrix b) M.toBilinForm=
   (fun i j:Fin 4=>M (b i) (b j)):=by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl
 rw [left,right] at h
 change Matrix.det (fun i j:Fin 4=>M (r (b i)) (r (b j))) = _
 rw [h]
 have bi (i:Fin 4):b i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by rfl
 simp only [bi]
 ring



theorem selected1103_retained_cp1196_same_k_physical_gram
    (hn : 0 < n) (hS : S.GeometryConditions)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D : GG07Data x d n S hn) (M : GG08Data x d n S hn g D)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∀ (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion)),
      ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX →
      ∀ z ∈ (D.charts.chart i).domain,
        (D.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion →
        ∃ L : PartialDiffeomorph (𝓡 4) (𝓡 4) E4
            (retainedOriginalComplementOpen x d S.completion D.charts.beta) ∞,
          ∃ W : Set E4, IsOpen W ∧ z ∈ W ∧ W ⊆ L.source ∧
            W ⊆ (D.charts.chart i).domain ∧ InjOn L W ∧
            InjOn (D.charts.chart i).projection W ∧
            (∀ t ∈ W, (D.charts.chart i).projection t ∉ actualTwoCapDivisor x d S.completion) ∧
            (∀ t ∈ W, (retainedOriginalComplementInclusion x d S.completion D.charts.beta (L t)).val =
              (D.charts.chart i).projection t) ∧
            let H := actualRetainedOriginalPoint x d n S D.charts.beta ∘ L
            let e := extChartAt (𝓡 4) (H z)
            let φ := e ∘ H
            ∀ K : Set E4, K ⊆ W ∩ H ⁻¹' e.source →
              ∀ t ∈ K,
                let b := EuclideanSpace.basisFun (Fin 4) ℝ
                let Bn : Matrix (Fin 4) (Fin 4) ℝ := fun j k => M.metric.tensor i t (b j) (b k)
                let Ba := ASDGeometry.chartMetricGram S.completion S.metricData.metric (H z) (φ t)
                Bn.det = (fderiv ℝ φ t).det ^ 2 * Ba.det ∧
                  gg09_1048GramDensity (M.metric.tensor i) t =
                    ENNReal.ofReal |(fderiv ℝ φ t).det| * ENNReal.ofReal (Real.sqrt Ba.det) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  intro _ambientCharts _ambientManifold _filledCharts _filledManifold gX res z hz reg
  obtain ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost⟩ :=
    selected1103_retained_cp1196_actual_injective_patch x d n S hn hS D i p bp hi z hz reg
  refine ⟨L,W,oW,zW,hLW,hWD,injL,injP,hReg,hPost,?_⟩
  intro H e φ K hK t ht b Bn Ba
  have smoothH : ContMDiffOn (𝓡 4) (𝓡 4) ∞ H W :=
    (actualRetainedOriginalPoint_smooth x d n S D.charts.beta).comp_contMDiffOn
      (L.contMDiffOn_toFun.mono hLW)
  have hc := hK ht
  have point : e.symm (φ t) = H t := e.left_inv hc.2
  let F : E4 →L[ℝ] E4 := fderiv ℝ φ t
  let E : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) e.symm (φ t)
  let G : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
    GG08Reentry1029.bilinear1029Pullback E (S.metricData.metric.tensor (e.symm (φ t)))
  have chain : mfderiv (𝓡 4) (𝓡 4) H t = E.comp F :=
    retained1103_cp1196_internal_extcoord_inverse_chain H (H z) W oW smoothH t hc
  have nativeSlots : Bn = (fun j k : Fin 4 => G (F (b j)) (F (b k))) := by
    funext j k
    have hs := retained1103_cp1196_internal_original_two_slots x d n S hn hS g D M i p bp hi
      gX res L W oW hLW hWD hPost t hc.1 (b j) (b k)
    change M.metric.tensor i t (b j) (b k) =
      S.metricData.metric.tensor (H t) (mfderiv (𝓡 4) (𝓡 4) H t (b j))
        (mfderiv (𝓡 4) (𝓡 4) H t (b k)) at hs
    change M.metric.tensor i t (b j) (b k) =
      S.metricData.metric.tensor (e.symm (φ t)) (E (F (b j))) (E (F (b k)))
    rw [point]
    exact hs.trans (congrArg (fun A : E4 →L[ℝ] E4 =>
      S.metricData.metric.tensor (H t) (A (b j)) (A (b k))) chain)
  have ambientSlots : Ba = (fun j k : Fin 4 => G (b j) (b k)) := rfl
  have det : Bn.det = F.toLinearMap.det ^ 2 * Ba.det := by
    calc
      Bn.det = _ := congrArg Matrix.det nativeSlots
      _ = F.toLinearMap.det ^ 2 * Matrix.det (fun j k : Fin 4 => G (b j) (b k)) :=
        retained1103_cp1196_actual_physical_linear_gram_det G F
      _ = _ := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
        F.toLinearMap.det ^ 2 * A.det) ambientSlots.symm
  refine ⟨det,?_⟩
  have root : Real.sqrt Bn.det = |F.toLinearMap.det| * Real.sqrt Ba.det := by
    rw [det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  change ENNReal.ofReal (Real.sqrt Bn.det) =
    ENNReal.ofReal |F.toLinearMap.det| * ENNReal.ofReal (Real.sqrt Ba.det)
  exact (congrArg ENNReal.ofReal root).trans (ENNReal.ofReal_mul (abs_nonneg _))

#print axioms selected1103_retained_cp1196_same_k_physical_gram
end KnotHolonomy.ContractRevision20261117.SourceForward0306
