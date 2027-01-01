import P029LocalComplex
import P029ComparisonSigns

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SignedLocal
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 DR01 SC20Actual P023LocalIntegration DR02ActualRelativeSignedSquares

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (s : Finset (P023DR04Labels.Label x d n hn raw))
local notation "W" => DR02RelativeWeightedOpenExtension.W x d n hn raw s
local instance : ∀q, AddCommGroup (localForms x d n hn W q) := fun _ => inferInstance
local instance : ∀q, Module ℂ (localForms x d n hn W q) := fun _ => inferInstance
local instance : ∀q, AddCommGroup (localRelative x d n hn W q) := fun _ => inferInstance
local instance : ∀q, Module ℂ (localRelative x d n hn W q) := fun _ => inferInstance

theorem sign_square (r : ℕ) : verticalSign r*verticalSign r=1 := by
  simp only [verticalSign,neg_mul_neg,←mul_pow]
  norm_num

theorem absolute (hs : s.Nonempty) : P029FiniteFiltration.ComparisonWitness
    (fun q => localForms x d n hn W q) (fun q => Cochain (originalSpecies x d n hn W) q)
    (fun q => (verticalSign s.card • localD x d n hn W q).toAddMonoidHom)
    (fun q => (verticalSign s.card • P029LocalComplex.absD x d n hn W q).toAddMonoidHom)
    (fun q => (P029LocalComplex.absolute x d n hn W q).toAddMonoidHom) :=
  P029FiniteFiltration.comparison_sign
    (fun q => localForms x d n hn W q) (fun q => Cochain (originalSpecies x d n hn W) q)
    (localD x d n hn W) (P029LocalComplex.absD x d n hn W)
    (fun q => (P029LocalComplex.absolute x d n hn W q).toAddMonoidHom)
    (verticalSign s.card) (sign_square s.card)
    (P029LocalComplex.absolute_comparison x d n hn raw s hs)

theorem relative (hs : s.Nonempty) : P029FiniteFiltration.ComparisonWitness
    (fun q => localRelative x d n hn W q) (fun q => RelativeCochain (originalPair x d n hn W) q)
    (fun q => (verticalSign s.card • localRelativeD x d n hn W q).toAddMonoidHom)
    (fun q => (verticalSign s.card • P029LocalComplex.relD x d n hn W q).toAddMonoidHom)
    (fun q => (P029LocalComplex.relative x d n hn W q).toAddMonoidHom) :=
  P029FiniteFiltration.comparison_sign
    (fun q => localRelative x d n hn W q) (fun q => RelativeCochain (originalPair x d n hn W) q)
    (localRelativeD x d n hn W) (P029LocalComplex.relD x d n hn W)
    (fun q => (P029LocalComplex.relative x d n hn W q).toAddMonoidHom)
    (verticalSign s.card) (sign_square s.card)
    (P029LocalComplex.relative_comparison x d n hn raw s hs)

theorem absolute_chain (q : ℕ) (a : localForms x d n hn W q) :
    (verticalSign s.card • P029LocalComplex.absD x d n hn W q)
      (P029LocalComplex.absolute x d n hn W q a) =
      P029LocalComplex.absolute x d n hn W (q+1)
        ((verticalSign s.card • localD x d n hn W q) a) := by
  change verticalSign s.card • P029LocalComplex.absD x d n hn W q
    (P029LocalComplex.absolute x d n hn W q a) =
    P029LocalComplex.absolute x d n hn W (q+1) (verticalSign s.card • localD x d n hn W q a)
  rw [P029LocalComplex.absolute_chain,map_smul]

theorem relative_chain (q : ℕ) (a : localRelative x d n hn W q) :
    (verticalSign s.card • P029LocalComplex.relD x d n hn W q)
      (P029LocalComplex.relative x d n hn W q a) =
      P029LocalComplex.relative x d n hn W (q+1)
        ((verticalSign s.card • localRelativeD x d n hn W q) a) := by
  change verticalSign s.card • P029LocalComplex.relD x d n hn W q
    (P029LocalComplex.relative x d n hn W q a) =
    P029LocalComplex.relative x d n hn W (q+1) (verticalSign s.card • localRelativeD x d n hn W q a)
  rw [P029LocalComplex.relative_chain,map_smul]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SignedLocal
