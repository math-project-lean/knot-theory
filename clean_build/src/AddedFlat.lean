import K036ExplicitApplication
import K036PhysicalDiagonals
import K036IncomingMassChart
import OutgoingMass
import LeftBackEnergy
import RetainedBackEnergy
import OutgoingRetainedCross
import FlatSymbol
import RightBackEnergy
import PhysicalTargetBack
import FlatSlots
import ClosedCoreDiagonal
import AddedBridge
import CapDiagonal

set_option linter.unusedSectionVars false
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4480000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Filter Topology
open scoped Topology ContDiff
namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeFiniteJets NativePositiveWeights P043GlobalAddedChartEnergy
open Knot036.Cutoff P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open P026FullBundle P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j:arg => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j:arg => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j:arg => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "enc" j:arg => selectedCoordinates x d n S hS hAb anchor hn (D7 j)
local notation "idx" j:arg => (D7 j).charts.finite.index

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)


local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "I₀" => w.Q.D7.native
local notation "X" => ActualTwoCapAttachment x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "p₀" => (0 : Fin (w.Q.D7.charts.finite.size+1))
local notation "full" => P043GlobalSelectedSourceEnergy.fullData x d n S hn anchor w hS hAb pos hR
local notation "W" => coreEquiv ((CC).ordered 1).toNativeLinearTransport (CC).weight
local notation "HA" j:arg => selectedHodgeTwo x d n S hn w.Q.g (D7 j) (D8 j) (FA j)
local notation "encA" j:arg => (enc j) (p₀)
local notation "Obs" => Knot036.SelectedOutput.observation x d n S hS hAb anchor hn w pos hR
local notation "extA" => expand x d n S hS hAb pos anchor hn w hR hphi mu
local notation "dom" j:arg => (D7 j).native.domain (p₀)
local notation "π₁" j:arg => (D7 j).native.projection (p₀)
local notation "col" j:arg => (FA j) (p₀)
local notation "metric₁" j:arg => (D8 j).metric
local notation "Obs₁" => readPair x d n S hS hAb pos anchor hn w hR
local notation "Ord₁" j:arg => NativeOrdered 4 1 (col j)
local notation "Ord₂" j:arg => NativeOrdered 4 2 (col j)

local notation "WA" j:arg => (fun y => (CC).weight.val ((π₁ j) y))
local notation "der" j:arg => (D7 j).native.derivative
local notation "addedCut" j:arg f:arg => (fun y => f ((π₁ j) y))

local notation "atJ" => InChart x d n S hS hAb pos anchor hn w hR hphi mu
local notation "G" j:arg => (D8 j).metric
local notation "C" j:arg => (CA j)
local notation "C₁" j:arg => (CA j).coefficient (p₀)
local notation "Γ" j:arg => (CA j).christoffel (p₀)
local notation "frame₁" j:arg y:arg => Geometry.GG37.nativeMetricFrame (D7 j).native (G j) (p₀) y

open P036OriginalTargetDensity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P037Hodge P037BandFields

private theorem first_slot {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : V ≃ₗᵢ[ℝ] AdjointModel)
    (b : Y ≃ₗᵢ[ℝ] AdjointModel) (r : V) (p : AdjointModel) (a : Y) (w c : ℝ)
    (hr : e r = w • p) (hp : p = c • b a) :
    r = w • c • b.trans e.symm a := by
  apply e.injective
  rw [hr,hp,map_smul,map_smul]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem second_slot {V Y Z U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (b : Y ≃ₗᵢ[ℝ] AdjointModel)
    (L : U ≃L[ℝ] Z) (D : U →L[ℝ] Z) (hD : D = L.toContinuousLinearMap)
    (p : AdjointModel × AdjointModel) (u : Y) (t : (Fin 2 → Z) → Y)
    (v : Fin 2 → U) (c : ℝ)
    (h : p = c • (b u, b (t (fun i => D (v i))))) :
    Prod.map e.symm e.symm p = c • (b.trans e.symm u,b.trans e.symm (t (fun i => L (v i)))) := by
  subst D
  subst p
  simp [Prod.smul_mk,map_smul]


-- Keep differentiation and both slot conversions over the atlas variables.
-- The concrete chart and its ordered transport are supplied only at the call.
section
open NativeInvariantSmoothing

private theorem flat_in_atlas
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
    {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (N : OriginalNativeAnalyticChannel)
    (conn : LocalConnectionCoefficients A V)
    (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (y : A.Model)
    (E : V i ≃ₗᵢ[ℝ] AdjointModel)
    (R : NativeLinearTransport A (fun b => NativeOrdered A.dimension 1 (V b)))
    (core : NativeCompactCore.Core A (fun b => NativeOrdered A.dimension 1 (V b)) R)
    (k weight : A.Model → ℝ)
    (P : A.Model → (Fin 1 → A.Model) → AdjointModel)
    (Q : (Fin 2 → A.Model) → AdjointModel × AdjointModel)
    (hread : ∀ z, z ∈ A.domain i → ∀ v, E (core.val i z v) = weight z • P z v)
    (hy : y ∈ A.domain i)
    (hk : DifferentiableAt ℝ k y) (hk₀ : ∀ z, 0 ≤ k z)
    (NL : NativeAdjointLaws N.atlas N.atlasLaws N.colour N.adjoint)
    (a : N.SourceCore) (l : N.atlas.Chart) (φ : A.Model → N.atlas.Model)
    (hy' : φ y ∈ N.atlas.domain l)
    (L : A.Model ≃L[ℝ] N.atlas.Model) (F : N.colour l ≃ₗᵢ[ℝ] AdjointModel)
    (e : Fin N.atlas.dimension ≃ Fin A.dimension)
    (hφ : ContDiffAt ℝ ∞ φ y)
    (hL : fderiv ℝ φ y = L.toContinuousLinearMap)
    (hg : ∀ v u, N.metric.tensor l (φ y) (L v) (L u) = g.tensor i y v u)
    (hstar : StarCopy H i y N.hodge l (φ y) L (F.trans E.symm))
    (hc : ∀ v u, conn.coefficient i y v u = 0)
    (hc' : ∀ v u, N.connection.coefficient l (φ y) v u = 0)
    (hm : ∀ v u, L (conn.christoffel i y v u) =
      fderiv ℝ (fderiv ℝ φ) y v u + N.connection.christoffel l (φ y) (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 y, k z ≠ 0 → weight z = N.weight.val (N.atlas.projection l (φ z)))
    (he : ∀ᶠ z in 𝓝 y, ∀ v : A.Model, P z ![v] =
       k z • F (a.val l (φ z) ![fderiv ℝ φ z v]))
    (ht : ∀ v, Q v =
       k y • (F ((nativeCore N NL a).1.val l (φ y) Fin.elim0),
        F ((nativeCore N NL a).2.val.val l (φ y) (fun u => fderiv ℝ φ y (v u))))) :
    SlotSymbol g H i y
      (project g H i y ((weight y)⁻¹ • orderedCovariantTensor conn i (core.val i) y))
      (fun v => Prod.map E.symm E.symm (Q v)) (fderiv ℝ k y)
      (sourceEnergy N 0 a (N.atlas.projection l (φ y))) := by
  let r := core.val i
  let T := fun v => Prod.map E.symm E.symm (Q v)
  let B := F.trans E.symm
  let u := nativeCore N NL a
  have hd : DifferentiableAt ℝ r y :=
    ((NativeCompactCore.core_smooth core i).differentiableOn (by simp)).differentiableAt
      ((A.domain_open i).mem_nhds hy)
  have he' : ∀ᶠ z in 𝓝 y, ∀ v : A.Model, r z ![v] =
      weight z • k z • B (a.val l (φ z) ![fderiv ℝ φ z v]) := by
    filter_upwards [he,(A.domain_open i).mem_nhds hy] with z hz hz'
    intro v
    exact first_slot E F (r z ![v]) (P z ![v]) (a.val l (φ z) ![fderiv ℝ φ z v])
      (weight z) (k z) (hread z hz' ![v]) (hz v)
  have ht' (v : Fin 2 → A.Model) : T v =
      k y • (B (u.1.val l (φ y) Fin.elim0), B (u.2.val.val l (φ y) (fun b => L (v b)))) := by
    exact second_slot E F L (fderiv ℝ φ y) hL (Q v) (u.1.val l (φ y) Fin.elim0)
      (fun q => u.2.val.val l (φ y) q) v (k y) (ht v)
  exact slot_flat conn g H i y N l (φ y) L B NL hy hy' e hg hstar φ k weight a r T
    rfl hφ hk hk₀ hd hL hc hc' hm hw he' ht'
end

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "readOne" => P043RotationFullOrderedSection.Data.value (D := QF) (r := 1)

theorem added_smooth (j : J) (z : E4) (hz : z ∈ dom j) :
    SmoothMetric ((G j).tensor (p₀)) z := by
  have h := ((D7 j).native.domain_open (p₀)).mem_nhds hz
  exact ⟨((G j).smooth (p₀)).contDiffAt h,(by filter_upwards [h] with q hq; exact (G j).symmetric (p₀) q hq),
     (G j).positive (p₀) z hz⟩

theorem added_star (j : J) (z : E4) {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : E4 →L[ℝ] E4 →L[ℝ] ℝ) (L : E4 ≃L[ℝ] E4) (F : Y ≃ₗᵢ[ℝ] AdjointModel)
    (ht : 0 < L.toLinearMap.det)
    (hm : ∀ v u, b (L v) (L u) = (G j).tensor (p₀) z v u)
    (a : NativeAlternating 4 2 Y) :
    let T := P030GG42Retained.alternatingPullbackEquiv 2 L (F.trans (encA j).symm)
    (HA j).star (p₀) z (T a) = T (P039CalibratedHodge.starOperator nativeBasis Y b a) := by
  let E := F.trans (encA j).symm
  let T := P030GG42Retained.alternatingPullbackEquiv 2 L E
  have hp := k036_call (selected_star x d n S hn w.Q.g (D7 j) (D8 j) (FA j)) [p₀,z,T a]
  have hs := P039CalibratedHodge.starOperator_actual nativeBasis Y b a
  k036_done hp.trans ((calibrated_copy ((G j).tensor (p₀) z) b L E ht hm a).trans (congrArg T hs.symm))


theorem flat_local
    (BL : NativeAdjointLaws (CC).atlas (CC).atlasLaws (CC).colour (CC).adjoint)
    (s : (CC).SourceCore) (t : (CC).TargetCore) (f : X → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f ((I₀).projection i z)) ((I₀).domain i))
    (hpos : ∀ p, 0 ≤ f p)
    (j : J) (y : E4) (hy : y ∈ dom j)
    (N : OriginalNativeAnalyticChannel)
    (NL : NativeAdjointLaws N.atlas N.atlasLaws N.colour N.adjoint)
    (a : N.SourceCore) (l : N.atlas.Chart) (φ : E4 → N.atlas.Model)
    (hy' : φ y ∈ N.atlas.domain l)
    (L : E4 ≃L[ℝ] N.atlas.Model) (F : N.colour l ≃ₗᵢ[ℝ] AdjointModel)
    (e : Fin N.atlas.dimension ≃ Fin 4)
    (hφ : ContDiffAt ℝ ∞ φ y)
    (hL : fderiv ℝ φ y = L.toContinuousLinearMap)
    (hg : ∀ v u, N.metric.tensor l (φ y) (L v) (L u) = (G j).tensor (p₀) y v u)
    (hstar : StarCopy (HA j) (p₀) y N.hodge l (φ y) L (F.trans (encA j).symm))
    (hc : ∀ v u, (C₁ j) y v u = 0)
    (hc' : ∀ v u, N.connection.coefficient l (φ y) v u = 0)
    (hm : ∀ v u, L ((Γ j) y v u) =
      fderiv ℝ (fderiv ℝ φ) y v u + N.connection.christoffel l (φ y) (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 y, f ((π₁ j) z) ≠ 0 → (WA j) z = N.weight.val (N.atlas.projection l (φ z)))
    (he : ∀ᶠ z in 𝓝 y, ∀ v : E4, (k036_call (readOne) [k036_call (full) [s],j,z]) ![v] =
       f ((π₁ j) z) • F (a.val l (φ z) ![fderiv ℝ φ z v]))
    (ht : ∀ v : Fin 2 → E4, k036_call (Obs) [t,j,y,v] =
       f ((π₁ j) y) • (F ((nativeCore N NL a).1.val l (φ y) Fin.elim0),
        F ((nativeCore N NL a).2.val.val l (φ y) (fun u => fderiv ℝ φ y (v u))))) :
    SymbolAt (CC) (nativeCore (CC) BL s - t) f ((π₁ j) y)
      (sourceEnergy N 0 a (N.atlas.projection l (φ y))) := by
  let k := addedCut j f
  let core := k036_call (extA) [W s,j]
  let P := fun (z : E4) (v : Fin 1 → E4) =>
    (k036_call (readOne) [k036_call (full) [s],j,z]) v
  let Q := k036_call (Obs) [t,j,y]
  have hread := k036_call (expand_weight x d n S hS hAb pos anchor hn w hR hphi mu) [s,j]
  have hk : DifferentiableAt ℝ k y :=
    (chart_smooth x d n S anchor hn w f hf j y hy).differentiableAt (by simp)
  let m := sourceEnergy N 0 a (N.atlas.projection l (φ y))
  have hk₀ : ∀ z, 0 ≤ k z := fun z => hpos _
  have h : k036_call (atJ) [s,t,f,m,j,y] := by
    -- Fix both independent universes of N before elaborating the remaining slots.
    k036_bind (flat_in_atlas N (CA j)) from_slots
      [G j,HA j,p₀,y,encA j,((D29 j).tensor.ordered 1).toNativeLinearTransport,
       core,k,WA j,P,Q,hread,hy,hk,hk₀,NL,a,l,φ,hy',L,F,e,hφ,hL,hg,hstar,hc,hc',hm,hw,he,ht]
  k036_bind (chart_symbol x d n S hS hAb pos anchor hn w hR hphi mu)
    from_slots [BL,s,t,f,m,j,y,hy,hk,h]

#print axioms added_smooth
#print axioms added_star
#print axioms flat_local
end Knot036.Added
end
