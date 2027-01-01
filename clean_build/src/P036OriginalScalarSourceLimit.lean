import P036OriginalScalarSmoothing
import P053E29RawOriginalNativePhysicalCore

/-! The actual original scalar finite deck-average chain fixes the SAME
rank-zero compact native core when the chosen compact cutoff is one on
its chart support. No auxiliary rank-zero alternating transport is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalScalarSourceLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeInvariantSmoothing NativeCompactTestStages
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4))
variable (s : nativeChartStage R0.toNativeLinearTransport i C)
attribute [local instance] Classical.propDecidable
local instance : NeZero (originalNativeOrder S i) :=
  ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩

def scalarSource (x : NativeE 4) : ASDAdjoint.AdjointModel :=
  s.val.val i x (fun j => Fin.elim0 j)

theorem scalarSource_deck (g : ZMod (originalNativeOrder S i))
    (x : NativeE 4) (hx : x ∈ originalNativeDomain S i) :
    scalarSource S R0 i C s (originalNativeDeck S i g x) =
      originalNativeColourDeck S i g (scalarSource S R0 i C s x) := by
  have h := congrArg
    (fun T : NativeOrdered 4 0 ASDAdjoint.AdjointModel => T (fun j => Fin.elim0 j))
    ((NativeCompactCore.core_compatible s.val).1 i g x hx)
  have h' := h.trans (R0.deck_apply i g x hx (s.val.val i x) (fun j => Fin.elim0 j))
  have hw : (fun j : Fin 0 => ((originalNativeAtlas S).deckDerivative i g x).symm
      (Fin.elim0 j)) = (fun j : Fin 0 => (Fin.elim0 j : NativeE 4)) :=
    Subsingleton.elim _ _
  change s.val.val i (originalNativeDeck S i g x) (fun j => Fin.elim0 j) =
    originalNativeColourDeck S i g (s.val.val i x
      (fun j => ((originalNativeAtlas S).deckDerivative i g x).symm (Fin.elim0 j))) at h'
  exact h'.trans (congrArg
    (fun v : Fin 0 → NativeE 4 => originalNativeColourDeck S i g (s.val.val i x v)) hw)

theorem scalarAverage_fixes (x : NativeE 4) (hx : x ∈ originalNativeDomain S i) :
    nativeColourAverage (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
      i (scalarSource S R0 i C s) x = scalarSource S R0 i C s x := by
  classical
  have hterm (g : ZMod (originalNativeOrder S i)) :
      originalNativeColourDeck S i (-g)
        (scalarSource S R0 i C s (originalNativeDeck S i g x)) =
          scalarSource S R0 i C s x := by
    rw [scalarSource_deck S R0 i C s g x hx]
    rw [← originalNativeColourDeck_add, neg_add_cancel, originalNativeColourDeck_zero]
  change (originalNativeOrder S i : ℝ)⁻¹ •
    (∑ g : ZMod (originalNativeOrder S i),
      originalNativeColourDeck S i (-g)
        (scalarSource S R0 i C s (originalNativeDeck S i g x))) = _
  simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)), one_smul]

theorem scalarCutoff_fixes (rho : NativeE 4 → ℝ)
    (hrho1 : ∀ x ∈ C, rho x = 1) :
    (fun x => rho x • scalarSource S R0 i C s x) = scalarSource S R0 i C s := by
  funext x
  by_cases hx : x ∈ C
  · rw [hrho1 x hx, one_smul]
  · have hz : scalarSource S R0 i C s x = 0 := by rw [scalarSource, s.property.1 x hx]; rfl
    rw [hz, smul_zero]

theorem scalarChain_fixes (rho : NativeE 4 → ℝ)
    (hrho1 : ∀ x ∈ C, rho x = 1) :
    (fun x => if x ∈ originalNativeDomain S i then
      nativeColourAverage (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
        i (fun y => rho y • scalarSource S R0 i C s y) x else 0) =
      scalarSource S R0 i C s := by
  classical
  funext x
  by_cases hx : x ∈ originalNativeDomain S i
  · rw [if_pos hx]
    exact (congrArg
      (fun f : NativeE 4 → ASDAdjoint.AdjointModel =>
        nativeColourAverage (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) i f x)
      (scalarCutoff_fixes S R0 i C s rho hrho1)).trans
        (scalarAverage_fixes S R0 i C s x hx)
  · rw [if_neg hx]
    exact (congrArg
      (fun T : NativeOrdered 4 0 ASDAdjoint.AdjointModel => T (fun j => Fin.elim0 j))
      (s.val.property.2.2.2 i x hx)).symm

#print axioms scalarSource_deck
#print axioms scalarAverage_fixes
#print axioms scalarChain_fixes
end KnotHolonomy.P036OriginalScalarSourceLimit

