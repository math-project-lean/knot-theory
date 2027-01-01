import KnotHolonomy.ProofExecution20261113.OriginalSignedPlaneCutoffRealizesTheFourDefectRows
import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect

universe u

/- The comparison takes place in the model. The tangent spaces at
   the two base points are definitionally the model, but the field β
   still depends on the point. Transport its argument at the same time. -/
private theorem transportPair
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (p q : P) (hp : p = q)
    (a b : Fin 2 → Model 4)
    (h : ∀ i, a i = b i) :
    β p a = β q b := by
  subst p
  rw [funext h]

/- Use the exact within-derivative in nativeCoordinate. Composing
   with the forward derivative cancels it before evaluating β. -/
private theorem nativeAtCenter
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q) :
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p)
    let c := chartAt (Model 4) q
    let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
    a₀ (c q) (fun i => mfderiv (𝓡 4) (𝓡 4) c q (v i) : Fin 2 → Model 4) =
      (β q v : ℂ) := by
  intro α c a₀
  let e := extChartAt (𝓡 4) q
  let L := mfderivWithin (𝓡 4) (𝓡 4) e.symm (Set.range (⇑(𝓡 4))) (e q)
  let T := mfderiv (𝓡 4) (𝓡 4) c q
  have he : q ∈ e.source := mem_extChartAt_source q
  have hcomp : L.comp T = ContinuousLinearMap.id ℝ (Model 4) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := q) he
  have hinv (i : Fin 2) : L (T (v i)) = v i :=
    congrArg (fun D : Model 4 →L[ℝ] Model 4 => D (v i)) hcomp
  have hread := transportPair β (e.symm (e q)) q (e.left_inv he)
    (fun i => L (T (v i))) v hinv
  exact congrArg Complex.ofReal hread

/- A two-element vector in the chart is the pushforward of the
   corresponding ordered pair. The orientation of the last three
   pairs is fixed by pairFirst and pairSecond, including (3,1). -/
private theorem sixRealCoordinates
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P]
    (β : ∀ p : P, TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (q : P) (E : Fin 4 → TangentSpace (𝓡 4) q) :
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p)
    let c := chartAt (Model 4) q
    let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4)
    let rows := fun j : Fin 6 => a₀ (c q) ![f (pairFirst j), f (pairSecond j)]
    let u := (WithLp.toLp 2 (fun j => β q ![E (pairFirst j), E (pairSecond j)]) :
      EuclideanSpace ℝ (Fin 6))
    (∀ j, rows j = (u j : ℂ)) ∧
      u = (WithLp.toLp 2 (fun j => (rows j).re) : EuclideanSpace ℝ (Fin 6)) := by
  intro α c a₀ f rows u
  have hall (j : Fin 6) : rows j = (u j : ℂ) := by
    let v := ![E (pairFirst j), E (pairSecond j)]
    have hv :
        ![f (pairFirst j), f (pairSecond j)] =
          (fun i => mfderiv (𝓡 4) (𝓡 4) c q (v i) : Fin 2 → Model 4) := by
      funext i
      fin_cases i <;> rfl
    dsimp only [rows]
    rw [hv]
    exact nativeAtCenter β q v
  refine ⟨hall, ?_⟩
  apply congrArg (WithLp.toLp 2 : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 6))
  funext j
  exact (congrArg Complex.re (hall j)).symm

/- The defect involves the omitted vectors in increasing order,
   whereas the four signed rows have their own order. Transport the
   whole exterior derivative first and keep these statements separate. -/
private theorem germReadings
    (a b : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (x : Plane) (h : a =ᶠ[𝓝 x] b)
    (f : Fin 4 → Plane)
    (v : EuclideanSpace ℝ (Fin 6)) (D : Fin 4 → ℝ) (R : ℝ)
    (hv : (WithLp.toLp 2 (fun j : Fin 6 =>
      (b x ![f (pairFirst j), f (pairSecond j)]).re) : EuclideanSpace ℝ (Fin 6)) = v)
    (hD : ∀ j : Fin 4,
      ![extDeriv b x ![f 1,f 2,f 3],extDeriv b x ![f 0,f 3,f 2],
        extDeriv b x ![f 0,f 1,f 3],extDeriv b x ![f 0,f 2,f 1]] j = (D j : ℂ))
    (hSq : (∑ j : Fin 4, ‖extDeriv b x (j.removeNth f)‖ ^ 2) =
      (∑ j : Fin 4, (D j) ^ 2))
    (hR : (∑ j : Fin 4, (D j) ^ 2) ≤ R) :
    (WithLp.toLp 2 (fun j : Fin 6 =>
      (a x ![f (pairFirst j), f (pairSecond j)]).re) : EuclideanSpace ℝ (Fin 6)) = v ∧
    (∀ j : Fin 4,
      ![extDeriv a x ![f 1,f 2,f 3],extDeriv a x ![f 0,f 3,f 2],
        extDeriv a x ![f 0,f 1,f 3],extDeriv a x ![f 0,f 2,f 1]] j = (D j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv a x (j.removeNth f)‖ ^ 2) =
      (∑ j : Fin 4, (D j) ^ 2) ∧
    (∑ j : Fin 4, ‖extDeriv a x (j.removeNth f)‖ ^ 2) ≤ R := by
  have h₀ := h.eq_of_nhds
  have h₁ : extDeriv a x = extDeriv b x := h.extDeriv_eq
  rw [h₀, h₁]
  exact ⟨hv, hD, hSq, hSq.le.trans hR⟩

/- For the core we must provide a genuine correction one-form, not just
   zero values on the frame. Its exterior derivative vanishes everywhere,
   so the corrected two-form agrees on a neighbourhood, including at
   points where derivatives of the native representative are taken. -/
private theorem coreGerm
    (a₀ Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (z : Plane) (hg : a₀ =ᶠ[𝓝 z] Z) (U : Set Plane) :
    let l := fun _ : Plane => (1 : ℝ)
    let B := fun _ : Plane => (0 : Plane [⋀^Fin 1]→L[ℝ] ℂ)
    let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    ContDiffOn ℝ ∞ l U ∧
    ContDiffOn ℝ ∞ B U ∧
    (∀ y, extDeriv B y = 0) ∧
    a₀ =ᶠ[𝓝 z] a := by
  intro l B a
  have hzero (y : Plane) : extDeriv B y = 0 := by
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM
      (n := 1) ℝ Plane ℂ
    change L (fderiv ℝ
      (fun _ : Plane => (0 : Plane [⋀^Fin 1]→L[ℝ] ℂ)) y) = 0
    rw [fderiv_fun_const]
    exact map_zero L
  have hproduct : (fun y => l y • B y) = B := by
    funext y
    exact one_smul ℝ (B y)
  refine ⟨contDiffOn_const, contDiffOn_const, hzero, ?_⟩
  filter_upwards [hg] with y hy
  change a₀ y = l y • (Z y - extDeriv B y) + extDeriv (fun t => l t • B t) y
  rw [hy, hproduct, hzero, sub_zero, add_zero]
  exact (one_smul ℝ (Z y)).symm

/- Set d = σ = 1 and ρ = 0. Supply all radial and tangential
   derivative slots and both kinds of zero correction rows. -/
private theorem coreRows
    (z : Plane) (f : Fin 4 → Plane)
    (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ)
    (hb : B z = 0) (hd : extDeriv B z = 0) :
    let l := fun _ : Plane => (1 : ℝ)
    let d : ℝ := 1
    let ρ : ℝ := 0
    let σ : ℝ := 1
    let B₀ : EuclideanSpace ℝ (Fin 3) := 0
    let C : EuclideanSpace ℝ (Fin 3) := 0
    l z = d ∧
    fderiv ℝ l z (f 0) = -(σ * ρ) ∧
    (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
    (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
    (∀ i : Fin 3,
      ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
        extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
    σ ^ 2 = 1 := by
  intro l d ρ σ B₀ C
  have hl : fderiv ℝ l z = 0 := by
    dsimp only [l]
    rw [fderiv_fun_const]
    rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, by simp [σ]⟩
  · simp [hl, ρ]
  · intro i
    rw [hl]
    rfl
  · intro i
    rw [hb]
    simp [B₀]
  · intro i
    rw [hd]
    fin_cases i <;> simp [C]

/- The omission order and the signed triple order have already been
   related on the plane. At the constant cutoff all four signed
   coefficients reduce to W, so the exact square sum is retained. -/
private theorem coreCoefficients
    (A : EuclideanSpace ℝ (Fin 3)) (W : Fin 4 → ℝ) :
    let V := EuclideanSpace ℝ (Fin 3)
    let d : ℝ := 1
    let ρ : ℝ := 0
    let σ : ℝ := 1
    let B₀ : V := 0
    let C : V := 0
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    six (d • A - (σ * ρ) • B₀) (d • A) = six A A ∧
    D = W ∧
    2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) = 2 * (∑ j : Fin 4, (W j) ^ 2) := by
  intro V d ρ σ B₀ C six D
  refine ⟨?_, ?_, ?_⟩
  · simp [d, ρ]
  · funext j
    cases j using Fin.cases with
    | zero => simp [D, d]
    | succ i => simp [D, d, ρ]
  · simp [d, ρ]

set_option maxHeartbeats 7500000 in

theorem nativeCutoffReadingsAndDefect :
  ∀ (x : TargetSpectralPoint) (disk : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} disk.disk n x.omega),
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    ∀ (m : ℕ) (q : P),
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
    let c := chartAt (Model 4) q
    let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
    let z := c q
    let u := (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
      EuclideanSpace ℝ (Fin 6))
    let err := ∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth f)‖ ^ 2
    ∀ (U : Set Plane) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ),
    IsOpen U → z ∈ U → ContDiffOn ℝ ∞ Z U →
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (A : V) (W : Fin 4 → ℝ),
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
    (∀ j : Fin 4,
      ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
        extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) →
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    (∀ j, a₀ z ![f (pairFirst j), f (pairSecond j)] = (u j : ℂ)) ∧
    (∀ (l : Plane → ℝ) (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ B U →
    let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    a₀ =ᶠ[𝓝 z] a →
    ∀ (d ρ σ : ℝ) (B₀ C : V),
    l z = d →
    fderiv ℝ l z (f 0) = -(σ * ρ) →
    (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) →
    (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) →
    (∀ i : Fin 3,
      ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
        extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) →
    σ ^ 2 = 1 →
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![f 1,f 2,f 3],extDeriv a₀ z ![f 0,f 3,f 2],
        extDeriv a₀ z ![f 0,f 1,f 3],extDeriv a₀ z ![f 0,f 2,f 1]] j = (D j : ℂ)) ∧
    err = (∑ j : Fin 4, (D j) ^ 2) ∧
    err ≤ 2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2)) ∧
    (a₀ =ᶠ[𝓝 z] Z →
    u = six A A ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![f 1,f 2,f 3],extDeriv a₀ z ![f 0,f 3,f 2],
        extDeriv a₀ z ![f 0,f 1,f 3],extDeriv a₀ z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
    err = (∑ j : Fin 4, (W j) ^ 2) ∧
    err ≤ 2 * (∑ j : Fin 4, (W j) ^ 2)) := by
  intro x disk n _ S P β E _hE _hpos m q α c a₀ f z u err
    U Z hU hz hZ V A W hmix hA hW six
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  have hc := sixRealCoordinates (β m) q (E q)
  have plane :=
    KnotHolonomy.ProofExecution20261113.OriginalSignedPlaneCutoffRealizesTheFourDefectRows.signed_plane_cutoff_realizes_the_four_defect_rows
      U hU
  refine ⟨hc.1, ?_, ?_⟩
  · intro l B hl hB a hg d ρ σ B₀ C hd hL hs hb hC hσ D
    obtain ⟨_, hv, hD, hSq, hR⟩ :=
      plane l Z B hl hZ hB z hz f d ρ σ A B₀ C W
        hd hL hs hmix hA hb hC hW
    have hnative := germReadings a₀ a z hg f
      (six (d • A - (σ * ρ) • B₀) (d • A)) D
      (2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2))
      hv hD hSq (hR hσ)
    exact ⟨hc.2.trans hnative.1, hnative.2⟩
  · intro hg
    let l := fun _ : Plane => (1 : ℝ)
    let B := fun _ : Plane => (0 : Plane [⋀^Fin 1]→L[ℝ] ℂ)
    let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    obtain ⟨hl, hB, hzero, ha⟩ := coreGerm a₀ Z z hg U
    obtain ⟨hd, hL, hs, hb, hC, hσ⟩ := coreRows z f B rfl (hzero z)
    obtain ⟨_, hv, hD, hSq, hR⟩ :=
      plane l Z B hl hZ hB z hz f 1 0 1 A 0 0 W
        hd hL hs hmix hA hb hC hW
    obtain ⟨hpair, hcoeff, hbound⟩ := coreCoefficients A W
    have hsum := congrArg (fun t : Fin 4 → ℝ => ∑ j : Fin 4, (t j) ^ 2) hcoeff
    have hread (j : Fin 4) :
        ![extDeriv a z ![f 1,f 2,f 3],extDeriv a z ![f 0,f 3,f 2],
          extDeriv a z ![f 0,f 1,f 3],extDeriv a z ![f 0,f 2,f 1]] j = (W j : ℂ) :=
      (hD j).trans (congrArg (fun t : Fin 4 → ℝ => (t j : ℂ)) hcoeff)
    have hsq :
        (∑ j : Fin 4, ‖extDeriv a z (j.removeNth f)‖ ^ 2) =
          (∑ j : Fin 4, (W j) ^ 2) :=
      hSq.trans hsum
    have hestimate :
        (∑ j : Fin 4, (W j) ^ 2) ≤ 2 * (∑ j : Fin 4, (W j) ^ 2) :=
      hsum.symm.le.trans ((hR hσ).trans hbound.le)
    have hnative := germReadings a₀ a z ha f
      (six A A) W (2 * (∑ j : Fin 4, (W j) ^ 2))
      (hv.trans hpair) hread hsq hestimate
    exact ⟨hc.2.trans hnative.1, hnative.2⟩

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (disk : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} disk.disk n x.omega),
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    ∀ (m : ℕ) (q : P),
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
    let c := chartAt (Model 4) q
    let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
    let z := c q
    let u := (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
      EuclideanSpace ℝ (Fin 6))
    let err := ∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth f)‖ ^ 2
    ∀ (U : Set Plane) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ),
    IsOpen U → z ∈ U → ContDiffOn ℝ ∞ Z U →
    let V := EuclideanSpace ℝ (Fin 3)
    ∀ (A : V) (W : Fin 4 → ℝ),
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) →
    (∀ i : Fin 3,
      ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) →
    (∀ j : Fin 4,
      ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
        extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) →
    let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    (∀ j, a₀ z ![f (pairFirst j), f (pairSecond j)] = (u j : ℂ)) ∧
    (∀ (l : Plane → ℝ) (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ B U →
    let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    a₀ =ᶠ[𝓝 z] a →
    ∀ (d ρ σ : ℝ) (B₀ C : V),
    l z = d →
    fderiv ℝ l z (f 0) = -(σ * ρ) →
    (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) →
    (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) →
    (∀ i : Fin 3,
      ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
        extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) →
    σ ^ 2 = 1 →
    let D : Fin 4 → ℝ := Fin.cons (d * W 0)
      (fun i : Fin 3 => d * W i.succ + σ * ρ * (A i - C i))
    u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![f 1,f 2,f 3],extDeriv a₀ z ![f 0,f 3,f 2],
        extDeriv a₀ z ![f 0,f 1,f 3],extDeriv a₀ z ![f 0,f 2,f 1]] j = (D j : ℂ)) ∧
    err = (∑ j : Fin 4, (D j) ^ 2) ∧
    err ≤ 2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2)) ∧
    (a₀ =ᶠ[𝓝 z] Z →
    u = six A A ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![f 1,f 2,f 3],extDeriv a₀ z ![f 0,f 3,f 2],
        extDeriv a₀ z ![f 0,f 1,f 3],extDeriv a₀ z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
    err = (∑ j : Fin 4, (W j) ^ 2) ∧
    err ≤ 2 * (∑ j : Fin 4, (W j) ^ 2)) := nativeCutoffReadingsAndDefect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect
