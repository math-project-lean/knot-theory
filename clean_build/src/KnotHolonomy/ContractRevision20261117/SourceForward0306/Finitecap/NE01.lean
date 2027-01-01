import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import P019ReceiverApplications
import NE01GC02ExactReplay
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01OrthogonalPort

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)

section RankTwoGram
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scalar reduction of the 2 by 2 Gram equations. The hypotheses are the
actual coefficient identities obtained from a symmetric positive metric. -/
private theorem gramSolve_first {a b c α β : ℝ} (hd : a*c-b^2 ≠ 0) :
    a*((c*α-b*β)/(a*c-b^2)) + b*((a*β-b*α)/(a*c-b^2)) = α := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply (div_eq_iff hd).2
  ring

private theorem gramSolve_second {a b c α β : ℝ} (hd : a*c-b^2 ≠ 0) :
    b*((c*α-b*β)/(a*c-b^2)) + c*((a*β-b*α)/(a*c-b^2)) = β := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply (div_eq_iff hd).2
  ring

private theorem gram_det_positive
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v, g u v = g v u)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (u v : V) (hu : u ≠ 0)
    (hSep : (g u u) • v - (g u v) • u ≠ 0) :
    0 < (g u u)*(g v v) - (g u v)^2 := by
  have ha := hpos u hu
  have h := hpos _ hSep
  have he :
      g ((g u u) • v - (g u v) • u) ((g u u) • v - (g u v) • u) =
       (g u u) * ((g u u) * (g v v) - (g u v)^2) := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hsym v u]
    ring
  rw [he] at h
  exact pos_of_mul_pos_right h (le_of_lt ha)

/-- Correction of an actual local frame lift into the normal complement.
It is intrinsically equal to the chosen lift, so each local formula glues. -/
private theorem gram_projection_of_spanning_pair [FiniteDimensional ℝ V]
    (E : Submodule ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (hsym : ∀ u v, g u v = g v u)
    (t₀ t₁ w : V) (h₀ : t₀ ∈ E) (h₁ : t₁ ∈ E)
    (hspan : ∀ t : E, ∃ x y : ℝ, (t : V) = x • t₀ + y • t₁)
    (hdet : (g t₀ t₀)*(g t₁ t₁) - (g t₀ t₁)^2 ≠ 0) :
    let a := g t₀ t₀
    let b := g t₀ t₁
    let c := g t₁ t₁
    let α := g w t₀
    let β := g w t₁
    ambientNormalProjection E g hpos w =
      w - ((c*α-b*β)/(a*c-b^2)) • t₀ - ((a*β-b*α)/(a*c-b^2)) • t₁ := by
  let a := g t₀ t₀
  let b := g t₀ t₁
  let c := g t₁ t₁
  let α := g w t₀
  let β := g w t₁
  let d := a*c-b^2
  let u := (c*α-b*β)/d
  let v := (a*β-b*α)/d
  let z := w - u • t₀ - v • t₁
  show ambientNormalProjection E g hpos w = z
  apply ambientNormalProjection_unique E g hpos
  · have hE := E.add_mem (E.smul_mem u h₀) (E.smul_mem v h₁)
    change w - (w-u • t₀-v • t₁) ∈ E
    convert hE using 1 <;> abel
  · have hq₀ : g z t₀ = 0 := by
      dsimp [z]
      simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [hsym t₁ t₀]
      change α-u*a-v*b=0
      have h := gramSolve_first (a := a) (b := b) (c := c) (α := α) (β := β) hdet
      change a*u+b*v=α at h
      linarith
    have hq₁ : g z t₁ = 0 := by
      dsimp [z]
      simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      change β-u*b-v*c=0
      have h := gramSolve_second (a := a) (b := b) (c := c) (α := α) (β := β) hdet
      change b*u+c*v=β at h
      linarith
    apply LinearMap.mem_ker.mpr
    ext t
    change g z (t : V) = 0
    obtain ⟨x,y,ht⟩ := hspan t
    rw [ht]
    simp [hq₀,hq₁]
end RankTwoGram


/- Direct dependencies for the remaining matched-chart part. They use the
actual positive normal patch (not a new independent coordinate frame). -/
private theorem actualPositivePatch_mem
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y ∈ (actualNormalPatch x d n S hn D7 P i.1).source :=
  (actualFrameCover x d n S hn D7 P).signedSource_subset
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hy

def actualChartTangent
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) : V2 →L[ℝ] V4 :=
  fderiv ℝ (actualFixedMap x d n S i.1) (extChartAt (M := Sigma) I2 i.1 y)

theorem actualChartTangent_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn I2 𝓘(ℝ, V2 →L[ℝ] V4) ∞
      (actualChartTangent x d n S hn D7 P i)
      ((positiveFrameCover x d n S hn D7 P).source i) := by
  have hc := (actualFixedDerivative_smooth x d n S hn D7 P i.1).contMDiffOn
  exact hc.comp
    ((contMDiffOn_extChartAt (I := I2) (M := Sigma) (x := i.1)).mono (fun y hy =>
      (actualPositivePatch_mem x d n S hn D7 P i y hy).1.1))
    (fun y hy => (actualNormalPatch x d n S hn D7 P i.1).domain_subset
      (actualPositivePatch_mem x d n S hn D7 P i y hy).2.2)

def actualChartMetric
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) :
    V4 →L[ℝ] V4 →L[ℝ] ℝ :=
  GC02.chartTensorRepr I4 (actualAuxiliaryMetric x d n S g).metric i.1.val y.val

theorem actualChartMetric_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn I2 𝓘(ℝ, V4 →L[ℝ] V4 →L[ℝ] ℝ) ∞
      (actualChartMetric x d n S hn D7 P g i)
      ((positiveFrameCover x d n S hn D7 P).source i) := by
  exact ((actualAuxiliaryMetric x d n S g).metric_smooth i.1.val).comp
    P.closedSurface.2.2.1.contMDiffOn (fun y hy =>
      ⟨(actualPositivePatch_mem x d n S hn D7 P i y hy).1.2, mem_univ _⟩)

theorem actualChartTangent_injective
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    Injective (actualChartTangent x d n S hn D7 P i y) := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp := actualPositivePatch_mem x d n S hn D7 P i y hy
  intro v w h
  apply congrArg Prod.fst
    ((p.block_invertible_at y hp).injective (show p.block y (v,0) = p.block y (w,0) from by
      simpa [p, TE09PhysicalNormal.ActualNormalPatch.block, blockMap_apply, actualChartTangent] using h))

theorem actualChartTangent_exact_range
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    (tangentPlaneAt x d n S y).map (actualAmbientChange x d n S i.1 y).toLinearMap =
      (actualChartTangent x d n S hn D7 P i y).toLinearMap.range := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  have hp := actualPositivePatch_mem x d n S hn D7 P i y hy
  have h (v : V2) : actualChartTangent x d n S hn D7 P i y
      (actualBaseChange x d n S i.1 y v) =
      (actualAmbientChange x d n S i.1 y)
        (mfderiv I2 I4 (Subtype.val : Sigma → X) y v) := by
    simpa [p,TE09PhysicalNormal.ActualNormalPatch.block,blockMap_apply,actualChartTangent] using
      p.block_first y hp v
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := hv
    exact ⟨_,h w⟩
  · rintro ⟨v,rfl⟩
    let w := (actualBaseChange x d n S i.1 y).inverse v
    have hw : actualBaseChange x d n S i.1 y w = v :=
      (actualBaseChange_invertible x d n S hn D7 P i.1 y hp.1.1).self_apply_inverse v
    exact ⟨mfderiv I2 I4 (Subtype.val : Sigma → X) y w, ⟨w,rfl⟩,
      ((h w).symm.trans (congrArg (actualChartTangent x d n S hn D7 P i y) hw))⟩

private theorem actualAmbientTrivialization_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    (trivializationAt V4 (TangentSpace I4) i.1.val).symmL ℝ y.val =
      (actualAmbientChange x d n S i.1 y).inverse := by
  let τ := trivializationAt V4 (TangentSpace I4) i.1.val
  let R := actualAmbientChange x d n S i.1 y
  have hp := actualPositivePatch_mem x d n S hn D7 P i y hy
  have hmem : y.val ∈ (chartAt V4 i.1.val).source := hp.1.2
  have hbase : y.val ∈ τ.baseSet := by
    simpa only [τ,TangentBundle.trivializationAt_baseSet] using hmem
  have hinv := actualAmbientChange_invertible x d n S hn D7 P i.1 y hp.1.2
  have hr : τ.continuousLinearMapAt ℝ y.val = R :=
    TangentBundle.continuousLinearMapAt_trivializationAt hp.1.2
  ext z
  apply hinv.injective
  change R (τ.symmL ℝ y.val z) = R (R.inverse z)
  calc
    R (τ.symmL ℝ y.val z) = z := by
      rw [← hr]
      exact τ.continuousLinearMapAt_symmL hbase z
    z = R (R.inverse z) := (hinv.self_apply_inverse z).symm

theorem actualChartMetric_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (u v : V4) :
    actualChartMetric x d n S hn D7 P g i y u v =
      actualMetricAt x d n S g y ((actualAmbientChange x d n S i.1 y).inverse u)
        ((actualAmbientChange x d n S i.1 y).inverse v) := by
  unfold actualChartMetric GC02.chartTensorRepr
  rw [actualAmbientTrivialization_readback x d n S hn D7 P i y hy]
  rfl


def chartTangentBasis : Module.Basis (Fin 2) ℝ V2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

def actualPositiveChartLift
    (i : (positiveFrameCover x d n S hn D7 P).Index) (p : Sigma × V2) : V4 :=
  actualAmbientChange x d n S i.1 p.1
    (positiveNormalLift x d n S hn D7 P i p.1 p.2)

private theorem chartGram_det
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    let G := actualChartMetric x d n S hn D7 P g i y
    let A := actualChartTangent x d n S hn D7 P i y
    let e := chartTangentBasis
    0 < (G (A (e 0)) (A (e 0))) * (G (A (e 1)) (A (e 1))) -
      (G (A (e 0)) (A (e 1)))^2 := by
  let G := actualChartMetric x d n S hn D7 P g i y
  let A := actualChartTangent x d n S hn D7 P i y
  let e := chartTangentBasis
  let R := actualAmbientChange x d n S i.1 y
  let t₀ := A (e 0)
  let t₁ := A (e 1)
  have hp := actualPositivePatch_mem x d n S hn D7 P i y hy
  have hR := actualAmbientChange_invertible x d n S hn D7 P i.1 y hp.1.2
  have hA : Injective A := actualChartTangent_injective x d n S hn D7 P i y hy
  have hsymm : ∀ u v, G u v = G v u := by
    intro u v
    change actualChartMetric x d n S hn D7 P g i y u v =
      actualChartMetric x d n S hn D7 P g i y v u
    rw [actualChartMetric_readback x d n S hn D7 P g i y hy u v,
        actualChartMetric_readback x d n S hn D7 P g i y hy v u]
    exact (actualAuxiliaryMetric x d n S g).metric_symm y.val _ _
  have hpos : ∀ v, v ≠ 0 → 0 < G v v := by
    intro v hv
    rw [show G v v = actualMetricAt x d n S g y (R.inverse v) (R.inverse v) from
      actualChartMetric_readback x d n S hn D7 P g i y hy v v]
    apply (actualAuxiliaryMetric x d n S g).metric_pos y.val
    intro hz
    exact hv ((hR.self_apply_inverse v).symm.trans (congrArg R hz |>.trans (map_zero R)))
  have hne : t₀ ≠ 0 := by
    intro hz
    have h := hA (hz.trans (map_zero A).symm)
    exact (e.ne_zero 0) h
  have hsep : (G t₀ t₀) • t₁ - (G t₀ t₁) • t₀ ≠ 0 := by
    intro hs
    have h := hA (show A ((G t₀ t₀) • e 1 - (G t₀ t₁) • e 0) = A 0 from by
      simpa only [map_sub,map_smul,map_zero,t₀,t₁] using hs)
    have h' := congrArg (fun w : V2 => e.repr w 1) h
    have hz : G t₀ t₀ = 0 := by
      simpa [Module.Basis.repr_self, show (1 : Fin 2) ≠ 0 by decide] using h'
    exact (ne_of_gt (hpos t₀ hne)) hz
  exact gram_det_positive G hsymm hpos t₀ t₁ hne hsep

def correctedPositiveChartLift
    (i : (positiveFrameCover x d n S hn D7 P).Index) (p : Sigma × V2) : V4 :=
  let G := actualChartMetric x d n S hn D7 P g i p.1
  let A := actualChartTangent x d n S hn D7 P i p.1
  let t₀ := A (chartTangentBasis 0)
  let t₁ := A (chartTangentBasis 1)
  let w := actualPositiveChartLift x d n S hn D7 P i p
  let a := G t₀ t₀
  let b := G t₀ t₁
  let c := G t₁ t₁
  let α := G w t₀
  let β := G w t₁
  w - ((c*α-b*β)/(a*c-b^2)) • t₀ - ((a*β-b*α)/(a*c-b^2)) • t₁

theorem correctedPositiveChartLift_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn ((I2).prod I2) I4 ∞ (correctedPositiveChartLift x d n S hn D7 P g i)
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ (univ : Set V2)) := by
  let U := (positiveFrameCover x d n S hn D7 P).source i ×ˢ (univ : Set V2)
  have hf : ContMDiffOn ((I2).prod I2) I2 ∞ (fun p : Sigma × V2 => p.1) U :=
    contMDiff_fst.contMDiffOn
  have hg := (actualChartMetric_smooth x d n S hn D7 P g i).comp hf (fun _ hp => hp.1)
  have hA := (actualChartTangent_smooth x d n S hn D7 P i).comp hf (fun _ hp => hp.1)
  have h₀ := hA.clm_apply (contMDiffOn_const (c := chartTangentBasis 0))
  have h₁ := hA.clm_apply (contMDiffOn_const (c := chartTangentBasis 1))
  have hw := positiveNormalLift_chart_smooth x d n S hn D7 P i
  have ha := (hg.clm_apply h₀).clm_apply h₀
  have hb := (hg.clm_apply h₀).clm_apply h₁
  have hc := (hg.clm_apply h₁).clm_apply h₁
  have hα := (hg.clm_apply hw).clm_apply h₀
  have hβ := (hg.clm_apply hw).clm_apply h₁
  have hd := (ha.mul hc).sub (hb.pow 2)
  have hne (p : Sigma × V2) (hp : p ∈ U) : _ := ne_of_gt (chartGram_det x d n S hn D7 P g i p.1 hp.1)
  exact hw.sub ((((hc.mul hα).sub (hb.mul hβ)).div₀ hd hne).smul h₀)
    |>.sub ((((ha.mul hβ).sub (hb.mul hα)).div₀ hd hne).smul h₁)


theorem actualOrthogonalRepresentative_chart_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) (w : V2) :
    actualAmbientChange x d n S i.1 y
      (actualOrthogonalRepresentative x d n S hn D7 P g D5 y
        (((positiveFrameCover x d n S hn D7 P).frame i y).symm w)) =
      correctedPositiveChartLift x d n S hn D7 P g i (y,w) := by
  let R := actualAmbientChange x d n S i.1 y
  let A := actualChartTangent x d n S hn D7 P i y
  let e := chartTangentBasis
  let t₀ := A (e 0)
  let t₁ := A (e 1)
  let E := tangentPlaneAt x d n S y
  let E' := E.map R.toLinearMap
  let G := actualChartMetric x d n S hn D7 P g i y
  let v := positiveNormalLift x d n S hn D7 P i y w
  let Q := actualQuotientAt x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5) y
  let L := actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y
  let z : V4 := L.equiv.symm (Q v)
  have hp := actualPositivePatch_mem x d n S hn D7 P i y hy
  have hR := actualAmbientChange_invertible x d n S hn D7 P i.1 y hp.1.2
  have hq : Q v = ((positiveFrameCover x d n S hn D7 P).frame i y).symm w :=
    positiveNormalLift_projection x d n S hn D7 P i y hy w
  have hu : ∀ s t, G s t = actualMetricAt x d n S g y (R.inverse s) (R.inverse t) :=
    actualChartMetric_readback x d n S hn D7 P g i y hy
  have hsym : ∀ s t, G s t = G t s := by
    intro s t
    rw [hu, hu]
    exact (actualAuxiliaryMetric x d n S g).metric_symm y.val _ _
  have hpos : ∀ s, s ≠ 0 → 0 < G s s := by
    intro s hnz
    rw [hu]
    apply (actualAuxiliaryMetric x d n S g).metric_pos y.val
    intro h0
    have hz : R (R.inverse s) = 0 :=
      (congrArg R h0).trans (map_zero R)
    exact hnz ((hR.self_apply_inverse s).symm.trans hz)
  have hE : E' = A.toLinearMap.range :=
    actualChartTangent_exact_range x d n S hn D7 P i y hy
  have h₀ : t₀ ∈ E' := by rw [hE]; exact ⟨e 0,rfl⟩
  have h₁ : t₁ ∈ E' := by rw [hE]; exact ⟨e 1,rfl⟩
  have hframe (t : E') : ∃ a b : ℝ, (t : V4) = a • t₀ + b • t₁ := by
    have hz : (t : V4) ∈ A.toLinearMap.range :=
      Eq.mp (congrArg (fun F : Submodule ℝ V4 => (t : V4) ∈ F) hE) t.property
    obtain ⟨u,hu₁⟩ := hz
    refine ⟨e.repr u 0,e.repr u 1,?_⟩
    have he : e.repr u 0 • e 0 + e.repr u 1 • e 1 = u := by
      simpa only [Fin.sum_univ_two] using e.sum_repr u
    rw [← hu₁]
    simpa only [map_add,map_smul,t₀,t₁,ContinuousLinearMap.coe_coe] using congrArg A he.symm
  have hdefect : R v - R z ∈ E' := by
    rw [← map_sub]
    exact ⟨v-z, L.inverse_defect v,rfl⟩
  have horth : R z ∈ metricNormal E' G := by
    apply LinearMap.mem_ker.mpr
    ext u
    change G (R z) (u : V4) = 0
    obtain ⟨t,ht,htu⟩ := u.property
    rw [← htu, hu]
    rw [show R.inverse (R z) = z from hR.inverse_apply_self z]
    have ht' : R.inverse (R.toLinearMap t) = t := hR.inverse_apply_self t
    exact (congrArg (fun s : V4 => actualMetricAt x d n S g y z s) ht').trans
      (L.inverse_orthogonal v ⟨t,ht⟩)
  have hdet := ne_of_gt (chartGram_det x d n S hn D7 P g i y hy)
  change R ((L.equiv.symm (((positiveFrameCover x d n S hn D7 P).frame i y).symm w)) : V4) = _
  rw [← hq]
  change R z = _
  have h1 := ambientNormalProjection_unique E' G hpos hdefect horth
  exact h1.symm.trans (gram_projection_of_spanning_pair E' G hpos hsym
    t₀ t₁ (R v) h₀ h₁ hframe hdet)

theorem actualOrthogonalRepresentative_chart_smooth
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    ContMDiffOn ((I2).prod I2) I4 ∞
      (fun p : Sigma × V2 => actualAmbientChange x d n S i.1 p.1
        (actualOrthogonalRepresentative x d n S hn D7 P g D5 p.1
          (((positiveFrameCover x d n S hn D7 P).frame i p.1).symm p.2)))
      ((positiveFrameCover x d n S hn D7 P).source i ×ˢ (univ : Set V2)) :=
  (correctedPositiveChartLift_smooth x d n S hn D7 P g i).congr
    (fun p hp => actualOrthogonalRepresentative_chart_readback x d n S hn D7 P g D5 i p.1 hp.1 p.2)

#print axioms actualOrthogonalRepresentative_chart_readback
#print axioms actualOrthogonalRepresentative_chart_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
