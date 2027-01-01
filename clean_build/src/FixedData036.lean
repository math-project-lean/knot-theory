import CapBalance036
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 24600000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "chosen26" => deck x d n S hS hAb pos anchor
open KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy (actualGeometryConditions_withWeight)
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open ActualReferenceIndexReduction ActualRegularOriginalHighFredholm
open ActualReferencePairClosure ActualReferencePairValueFaithful
open ActualReferencePairOutputWeightTransport ActualReferencePairFredholm
variable (ρ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ)
def fixedMinus (r : ℝ) := NativeGraph.piece
  (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B chosen26 r (-r))
  (P043IncomingPhysicalChannel.coefficientLaws x d n hn S hS hAb anchor w.B chosen26 r (-r))

def fixedPlus (r : ℝ) := NativeGraph.piece
  (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B chosen26 r (-r))
  (P043OutgoingPhysical.coefficientLaws x d n hn S hS hAb anchor w.B chosen26 r (-r))

local notation "M₀" => fixedMinus x d n S hS hAb pos anchor hn w
local notation "P₀" => fixedPlus x d n S hS hAb pos anchor hn w


def fixedTest : Prop :=
  ((M₀) (ρ false)).D.IsFredholm → ((P₀) (ρ true)).D.IsFredholm →
    ((M₀) (ρ false)).D.index + ((P₀) (ρ true)).D.index = -4



theorem same_rates : cap_balance x d n S hS hAb pos anchor hn w ↔
    fixedTest x d n S hS hAb pos anchor hn w S.delta := by
  have e (P : Bool → Prop) (Q : Prop) : (P false → P true → Q) ↔ ((∀ i, P i) → Q) :=
    ⟨fun h f => h (f false) (f true),fun h a b => h fun i => by cases i <;> assumption⟩
  have er : effectiveRate (reducible:=fun _ => True) (delta:=S.delta) = S.delta := by
    funext i
    simp [effectiveRate]
  unfold cap_balance
  refine Iff.trans (e _ _).symm ?_
  refine Iff.trans ?_ (congrArg (fixedTest x d n S hS hAb pos anchor hn w) er).to_iff
  k036_done @Iff.rfl (fixedTest x d n S hS hAb pos anchor hn w
    (effectiveRate (reducible:=fun _ => True) (delta:=S.delta)))

open Geometry.GG41Original Geometry.GG41Product
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open MeasureTheory

private theorem unique_cell_of_disjoint_cover {α : Type*} {ι : Type*} (F : ι → Set α)
    (disj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (cover : (⋃ i, F i) = Set.univ) (y : α) : ∃! i, y ∈ F i := by
  have hy : y ∈ ⋃ i, F i := by rw [cover]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  exact ⟨i, hi, fun j hj => Classical.byContradiction fun ne =>
    Set.disjoint_left.mp (disj j i ne) hj hi⟩

include pos hS in
theorem common_seed :
    ∃ w : Paired x d n S hn anchor,
      ∀ (δ : Bool → ℝ) (ψ : ASDGeometry.Complement S.completion → ℝ),
      ∃ w' : Paired x d n (withWeight S δ ψ) hn anchor,
        w'.B.g = w.B.g ∧ w'.B.sigma = w.B.sigma ∧ w'.B.nu = w.B.nu ∧
        w'.B.W = w.B.W ∧ w'.B.V = w.B.V ∧ w'.B.gamma = w.B.gamma := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  have seed := Geometry.GG02.exactR013_sameWitness_physicalMetricCompletionMeasure x d n S hS hn anchor
  refine Exists.elim seed fun g hg => ?_
  refine Exists.elim hg fun σ hσ => ?_
  refine Exists.elim hσ fun ν hν => ?_
  refine Exists.elim hν fun U hU => ?_
  refine Exists.elim hU fun V hV => ?_
  refine Exists.elim hV fun β hγ => ?_
  refine Exists.elim hγ fun gX hgX => ?_
  refine Exists.elim hgX fun μ hμ => ?_
  have base := hμ.1
  have phys := base.1
  have hβ := base.2.1
  have hw := base.2.2.1
  have hb := base.2.2.2.1
  have rest := base.2.2.2.2
  have res := rest.1
  have meas := rest.2.1
  have fin := rest.2.2.1
  have hOut := rest.2.2.2.1
  have hIn := rest.2.2.2.2.1
  have hRet := rest.2.2.2.2.2
  have nul := hμ.2.2.2.2.1
  have pm := hμ.2.2.2.2.2.1
  let mkPair (δ : Bool → ℝ) (ψ : ASDGeometry.Complement S.completion → ℝ) :
      Paired x d n (withWeight S δ ψ) hn anchor := by
    let T := withWeight S δ ψ
    letI : TopologicalSpace (ActualTwoCapAttachment x d T.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d T.completion
    have G := actualGeometryConditions_withWeight S hS δ ψ
    have D1 := GG01Data.ofActual x d n hn T G pos
    have D2 := GG02Data.ofPhysical x d n T G hn anchor g σ ν U V β gX phys res
    have D3 := GG03Data.ofPhysical x d n T G hn anchor g σ ν U V β phys D1 D2
    have D5 := GG05Data.ofRegistered x d n T G hn anchor g σ ν U V β phys D3
    have D4 := GG05Data.original04BView x d n T hn g β D5
    let A := GG06Data.ofActualSameBeta x d n T hn β hβ hw
    let D7 := GG07Data.ofRegistered A g D5
    let D8 := GG08Data.ofSameWitness x d n T hn G anchor g σ ν U V phys D7 gX res
    have slots : GG08Data.actual1049RegularLaw x d n T hn g D7 D8 gX :=
      fun i z hz reg P zp post u v =>
        GG08Data.actual1049_regular_readback x d n T hn G anchor g σ ν U V
          phys D7 D8 i z hz reg gX res P zp post u v
    have localEq := selected1103_actual_four_chart_dispatch x d n T hn G anchor g σ ν U V
      phys D7 D8 μ meas hIn hRet nul gX res
    have hsum := selected1103_actual_finite_normalized_measure_sum x d n T hn g D7 D8 μ localEq
    let F := hsum.choose
    have mF := hsum.choose_spec.1
    have sF := hsum.choose_spec.2.1
    have dF := hsum.choose_spec.2.2.1
    have cF := hsum.choose_spec.2.2.2.1
    have hQ := hsum.choose_spec.2.2.2.2.1
    have hint := hsum.choose_spec.2.2.2.2.2
    let D11 : GG11Data x d n T hn g ν β μ D7 D8 := {
      native := {
        cell := F
        cellBorel := mF
        cellSub := sF
        cellDisjoint := dF
        cellCover := cF
        cellOnce := unique_cell_of_disjoint_cover F dF cF
        chartOrder := fun i => ⟨D7.native.order_pos i,rfl⟩
        gramSmooth := fun i => (GG09Selected1061.selected_realGram_smooth_positive x d n T hn g D7 D8 i).1
        gramPositive := fun i => (GG09Selected1061.selected_realGram_smooth_positive x d n T hn g D7 D8 i).2
        gramAxisNull := GG09Selected1061.actual_exhaustion_axis_null x d n T hn g D7 D8
        normalizedAxisNull := GG09Selected1061.actual_normalized_chart_axis_null x d n T hn g D7 D8
        physicalAxisNull := nul
        fullChartReadback := localEq
        finite := fin
        integrationReadback := hQ
        lintegralReadback := hint }
      betaEq := rfl
      outgoing := hOut
      incoming := hIn
      retained := hRet
      retainedTwoSlots := retained1065_original_native_metric_law x d n T G
      retainedGramVolume := fun a => retained1065_original_Gram_volume x d n T G a }
    let Q : P026OriginalContext.C0 x d n T hn anchor := {
      g := g, nu := ν, beta := β, mu := μ, D7 := D7, D8 := D8
      betaEq := rfl, D5 := D5, D11 := D11
      physical := ⟨σ,U,V,gX,phys,hβ,hw,hb,res,res,slots,meas,fin,nul,pm⟩ }
    let B : GG41OriginalSelection x d n T hn anchor :=
      ⟨g,σ,ν,U,V,β,gX,μ,D7,D8,
       (fun p => ⟨(T.atlas.charts p).positive_order,(T.atlas.charts p).original_cover_integrality⟩),
       phys,hβ,hw,hb,res,meas,fin,nul,pm,D5,rfl,D2,D3,D4⟩
    exact ⟨Q,B,rfl,rfl,rfl,rfl,rfl,HEq.rfl⟩
  refine ⟨mkPair S.delta S.weight,fun δ ψ => ⟨mkPair δ ψ,?_⟩⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms fixedMinus
#print axioms fixedPlus
#print axioms fixedTest
#print axioms same_rates
#print axioms common_seed
end Knot036.Neck
end
