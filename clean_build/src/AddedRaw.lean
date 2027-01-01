import K036ExplicitApplication
import K036PhysicalDiagonals
import K036IncomingMassChart
import OutgoingMass
import LeftBackEnergy
import RetainedBackEnergy
import OutgoingRetainedCross
import RightBackEnergy
import PhysicalTargetBack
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

private theorem resolve_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (t : AdjointModel × AdjointModel) (a b : V) (c : ℝ)
    (h : t = c • (e a,e b)) : Prod.map e.symm e.symm t = c • (a,b) := by
  subst t
  simp [Prod.smul_mk,map_smul]

private theorem resolve_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (r a : NativeOrdered 4 1 V)
    (p q : ℝ) (D : (Fin 1 → E4) → AdjointModel)
    (hr : ∀ v, e (r v) = p • D v)
    (ha : ∀ v, D v = q • e (a v)) : r = p • q • a := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply e.injective
  change e (r v) = e (p • q • a v)
  rw [hr v, ha v, map_smul, map_smul]

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "readOne" => P043RotationFullOrderedSection.Data.value (D := QF) (r := 1)

theorem expand_from_raw (s : (CC).SourceCore) (j : J) (y : E4)
    (hy : y ∈ dom j) (f : X → ℝ) (a : Ord₁ j)
    (he : ∀ v, (k036_call (readOne) [k036_call (full) [s],j,y]) v = f ((π₁ j) y) • (encA j) (a v)) :
    (k036_call (extA) [W s,j]).val (p₀) y = (WA j) y • f ((π₁ j) y) • a := by
  let r := (k036_call (extA) [W s,j]).val (p₀) y
  let D := fun v : Fin 1 → E4 => (k036_call (readOne) [k036_call (full) [s],j,y]) v
  have h := k036_call (expand_weight x d n S hS hAb pos anchor hn w hR hphi mu) [s,j,y,hy]
  k036_bind (resolve_one (encA j)) from_slots [r,a,(WA j) y,f ((π₁ j) y),D,h,he]

section RawSlots

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (L : LocalConnectionCoefficients A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (y : A.Model)

local notation "RawOne" => NativeOrdered A.dimension 1 (V i)
local notation "RawTwo" => NativeOrdered A.dimension 2 (V i)
local notation "RawZero" => NativeOrdered A.dimension 0 (V i)

-- Form the two original jet predicates once with the atlas and fibre still abstract.
private abbrev rawProjection (c : A.Model → ℝ) (b : A.Model → RawOne)
    (a₀ : RawZero) (a₂ : RawTwo) : Prop :=
  let P := project g H i y ((c y)⁻¹ •
    P043NativeTensorAlgebra.jet (L.christoffel i) (L.coefficient i) b 1 y)
  P.1 = a₀ Fin.elim0 ∧ ∀ v, P.2 v = a₂ v

private abbrev rawEnergy (u : A.Model → RawOne) (m : ℝ) : Prop :=
  P043NativeTensorAlgebra.jetEnergy (L.christoffel i) (L.coefficient i) u 0
    (Geometry.GG37.nativeMetricFrame A g i y) y = m

private theorem rawSlots (hy : y ∈ A.domain i)
    (e : V i ≃ₗᵢ[ℝ] AdjointModel)
    (k : A.Model → ℝ) (hk : DifferentiableAt ℝ k y) (hk₀ : ∀ z, 0 ≤ k z)
    (r u b : A.Model → RawOne) (wt c : A.Model → ℝ)
    (D : A.Model → (Fin 1 → A.Model) → AdjointModel)
    (T : (Fin 2 → A.Model) → AdjointModel × AdjointModel)
    (hcy : 0 < c y) (hw : ∀ᶠ z in 𝓝 y, k z ≠ 0 → wt z = c z)
    (hb : DifferentiableAt ℝ b y) (ha : ∀ᶠ z in 𝓝 y, b z = c z • u z)
    (he : ∀ᶠ z in 𝓝 y, ∀ v, D z v = k z • e (u z v))
    (hread : ∀ z ∈ A.domain i, (∀ v, D z v = k z • e (u z v)) →
      r z = wt z • k z • u z)
    (a₀ : RawZero) (a₂ : RawTwo)
    (hT : ∀ v, T v = k y • (e (a₀ Fin.elim0), e (a₂ v)))
    (hp : rawProjection L g H i y c b a₀ a₂)
    (m : ℝ) (hm : rawEnergy L g i y u m) :
    SlotSymbol g H i y (project g H i y ((wt y)⁻¹ • orderedCovariantTensor L i r y))
      (fun v => Prod.map e.symm e.symm (T v)) (fderiv ℝ k y) m := by
  have he' : ∀ᶠ z in 𝓝 y, r z = wt z • k z • u z := by
    filter_upwards [he, (A.domain_open i).mem_nhds hy] with z hz hz'
    exact hread z hz' hz
  exact on_local_slots L g H i y k hk hk₀ r u b
    (fun v => Prod.map e.symm e.symm (T v)) wt c hcy hw hb ha he' a₀ a₂
    (fun v => resolve_pair e (T v) (a₀ Fin.elim0) (a₂ v) (k y) (hT v)) hp m hm

end RawSlots

theorem raw_symbol
    (BL : NativeAdjointLaws (CC).atlas (CC).atlasLaws (CC).colour (CC).adjoint)
    (s : (CC).SourceCore) (t : (CC).TargetCore) (f : X → ℝ) (m : ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f ((I₀).projection i z)) ((I₀).domain i))
    (hpos : ∀ p, 0 ≤ f p)
    (j : J) (y : E4) (hy : y ∈ dom j)
    (u b : E4 → Ord₁ j) (c : E4 → ℝ)
    (hcy : 0 < c y) (hw : ∀ᶠ z in 𝓝 y, f ((π₁ j) z) ≠ 0 → (WA j) z = c z)
    (hb : DifferentiableAt ℝ b y)
    (ha : ∀ᶠ z in 𝓝 y, b z = c z • u z)
    (he : ∀ᶠ z in 𝓝 y, ∀ v, (k036_call (readOne) [k036_call (full) [s],j,z]) v = f ((π₁ j) z) • (encA j) (u z v))
    (a₀ : NativeOrdered 4 0 (col j)) (a₂ : Ord₂ j)
    (hT : ∀ v : Fin 2 → E4, k036_call (Obs) [t,j,y,v] =
       f ((π₁ j) y) • ((encA j) (a₀ Fin.elim0), (encA j) (a₂ v)))
    (hp : k036_call (rawProjection (CA j) (G j) (HA j)) [p₀,y,c,b,a₀,a₂])
    (hm : k036_call (rawEnergy (CA j) (G j)) [p₀,y,u,m]) :
    SymbolAt (CC) (nativeCore (CC) BL s - t) f ((π₁ j) y) m := by
  let k := addedCut j f
  let r := (k036_call (extA) [W s,j]).val (p₀)
  let D := fun (z : E4) (v : Fin 1 → E4) =>
    (k036_call (readOne) [k036_call (full) [s],j,z]) v
  let T := k036_call (Obs) [t,j,y]
  let hread := fun (z : E4) (hz : z ∈ dom j) =>
    k036_call (expand_from_raw x d n S hS hAb pos anchor hn w hR hphi mu)
      [s,j,z,hz,f,u z]
  have hk : DifferentiableAt ℝ k y :=
    (chart_smooth x d n S anchor hn w f hf j y hy).differentiableAt (by simp)
  have hk₀ : ∀ z, 0 ≤ k z := fun z => hpos _
  have h : k036_call (atJ) [s,t,f,m,j,y] := by
    k036_bind (rawSlots (CA j) (G j) (HA j)) from_slots
      [p₀,y,hy,encA j,k,hk,hk₀,r,u,b,WA j,c,D,T,hcy,hw,hb,ha,he,hread,a₀,a₂,hT,hp,m,hm]
  k036_bind (chart_symbol x d n S hS hAb pos anchor hn w hR hphi mu)
    from_slots [BL,s,t,f,m,j,y,hy,hk,h]

#print axioms expand_from_raw
#print axioms raw_symbol
end Knot036.Added
end
