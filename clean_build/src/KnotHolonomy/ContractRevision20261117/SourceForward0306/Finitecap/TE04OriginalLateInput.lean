import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalFullContract
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalShuffleProjectionDescent

/-! Exact source-only CP029. Retain *real* original late TopologyData and
its T.Conditions in the same selected geometry, export naturality of the
constructed K, and apply the actual TE04 raw fields to the TE05 H² slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04
open TE03.PureAW TE03.OriginalSurface
open UniversalProduct NormalizedProduct CohomologyReceiver

universe u
section Natural

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (D7 : GG07Data x d n S hn)
local notation "Σ₀" => SigmaTop x d n S
local notation "C₀" => SurfaceChains x d n S
local notation "T₀" => SurfaceTensor x d n S

/-- The actual chosen homotopy component, not a fresh generic witness. -/
theorem actualProductHomotopy_K (i j : ℕ) :
    (actual x d n S hn D7).productHomotopy.hom i j =
      originalK Σ₀ Σ₀ i j := rfl

theorem actualProductK_natural_into (U V : TopCat.{0})
    (f : U ⟶ Σ₀) (g : V ⟶ Σ₀) (i j : ℕ) :
    (originalChainPush (actualProductMap f g)).f i ≫
      (actual x d n S hn D7).productHomotopy.hom i j =
      originalK U V i j ≫ (originalChainPush (actualProductMap f g)).f j := by
  rw [actualProductHomotopy_K]
  exact originalK_natural f g i j

theorem actualProductK_natural_from (U V : TopCat.{0})
    (f : Σ₀ ⟶ U) (g : Σ₀ ⟶ V) (i j : ℕ) :
    (originalChainPush (actualProductMap f g)).f i ≫ originalK U V i j =
      (actual x d n S hn D7).productHomotopy.hom i j ≫
        (originalChainPush (actualProductMap f g)).f j := by
  rw [actualProductHomotopy_K]
  exact originalK_natural f g i j

/-- Direct transport of the same actual K to the same normalized maps,
with both genuine original shuffle degeneracy spans annihilated. -/
def actualNormalizedProductHomotopy_from_literal_descent :
    Homotopy (𝟙 (ProductN Σ₀ Σ₀))
      ((actual x d n S hn D7).AW_N ≫ (actual x d n S hn D7).shuffle_N) :=
  originalNormalizedProductHomotopy_direct Σ₀ Σ₀

end Natural

section Late
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "C₀" => SurfaceChains x d n S
local notation "T₀" => SurfaceTensor x d n S

/-- Assemble the exact late family over a small nominal carrier first. -/
structure ActualLateTE05Data (M : Type) (canonical : M) (conditions : Prop)
    (twice : M → Prop) where
  topologyConditions : conditions
  chainData : M
  chainData_original : chainData = canonical
  degreeTwo_inverse : twice chainData

/-- Literal specialization to the real original late TopologyData, its
Conditions, and the same original checked TE04 on the same surface. -/
abbrev ActualLateTE05Input (T : TopologyData d.disk) (hn : 0 < n)
    (D7 : GG07Data x d n S hn) :=
  ActualLateTE05Data (TE04Data x d n S hn D7) (actual x d n S hn D7) T.Conditions
    (fun C : TE04Data x d n S hn D7 => ActualTwoPullbackEquivalence C.AW C.shuffle)

namespace ActualLateTE05Input
variable {x d n S} {T : TopologyData d.disk} {hn : 0 < n}
  {D7 : GG07Data x d n S hn} (R : ActualLateTE05Input x d n S T hn D7)

def topologyConditions := ActualLateTE05Data.topologyConditions R
def chainData := ActualLateTE05Data.chainData R
def chainData_original := ActualLateTE05Data.chainData_original R
def degreeTwo_inverse := ActualLateTE05Data.degreeTwo_inverse R

end ActualLateTE05Input

/-- Retain original x,d,n,S then T and hT, before the later chain-caller
material. The thin TE05 receiver uses both *actual* raw homotopies. -/
def actualTE05_original_late_input (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) :
    ActualLateTE05Input x d n S T hn D7 where
  topologyConditions := hT
  chainData := actual x d n S hn D7
  chainData_original := rfl
  degreeTwo_inverse :=
    let B := actual x d n S hn D7
    original_actual_two_pullback_equivalence B.AW B.shuffle B.productHomotopy B.tensorHomotopy

theorem actualTE05_original_late_H2_pointwise (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (a : OriginalCohomologyTwo C₀) (b : OriginalCohomologyTwo T₀) :
    let B := (actualTE05_original_late_input x d n S T hT hn D7).chainData
    originalCohomologyTwoPull B.AW (originalCohomologyTwoPull B.shuffle a) = a ∧
      originalCohomologyTwoPull B.shuffle (originalCohomologyTwoPull B.AW b) = b := by
  let R := actualTE05_original_late_input x d n S T hT hn D7
  exact ⟨congrArg (fun f : OriginalCohomologyTwo C₀ →ₗ[ℚ] OriginalCohomologyTwo C₀ => f a)
      R.degreeTwo_inverse.on_source,
    congrArg (fun f : OriginalCohomologyTwo T₀ →ₗ[ℚ] OriginalCohomologyTwo T₀ => f b)
      R.degreeTwo_inverse.on_target⟩

end Late

#print axioms actualProductK_natural_into
#print axioms actualProductK_natural_from
#print axioms actualNormalizedProductHomotopy_from_literal_descent
#print axioms actualTE05_original_late_input
#print axioms actualTE05_original_late_H2_pointwise

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04
