import TE06OriginalNormalizedCupCross

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface

theorem originalGradedCrossCup_Koszul (X Y : TopCat.{0})
    (a c : OriginalGradedCochain X) (b d : OriginalGradedCochain Y)
    (ha : originalGradedCocycle X a) (hb : originalGradedCocycle Y b)
    (hc : originalGradedCocycle X c) (hd : originalGradedCocycle Y d) :
    originalGradedCohomologous (actualProduct X Y)
      (originalGradedNormalizedCup (actualProduct X Y) (originalGradedNormalizedCross X Y a b)
        (originalGradedNormalizedCross X Y c d))
      (originalGradedScale (actualProduct X Y) ((-1 : ℤ)^(b.1*c.1))
        (originalGradedNormalizedCross X Y (originalGradedNormalizedCup X a c)
          (originalGradedNormalizedCup Y b d))) := by
  let F := actualProduct X Y
  let S := originalGradedScale F ((-1 : ℤ)^(b.1*c.1))
  let N := originalGradedNormalizedCross X Y
  let A := originalGradedRawCross X Y
  let u := originalGradedCup X a c
  let v := originalGradedCup Y b d
  let u' := originalGradedNormalizedCup X a c
  let v' := originalGradedNormalizedCup Y b d
  have h₁ : originalGradedCohomologous F
      (originalGradedNormalizedCup F (N a b) (N c d))
      (originalGradedCup F (N a b) (N c d)) :=
    originalGradedNormalizedCup_cohomologous_raw F _ _
      (originalGradedNormalizedCross_cocycle X Y a b ha hb)
      (originalGradedNormalizedCross_cocycle X Y c d hc hd)
  have h₂ : originalGradedCohomologous F
      (originalGradedCup F (N a b) (N c d)) (originalGradedCup F (A a b) (A c d)) := by
    refine originalGradedCup_cohomologous_of_pair F
      (originalGradedNormalizedCross_cohomologous_raw X Y a b ha hb)
      (originalGradedNormalizedCross_cohomologous_raw X Y c d hc hd) ?_ ?_
    · change originalGradedCocycle F (originalGradedRawCross X Y a b)
      rw [originalGradedRawCross_proj]
      exact originalGradedCup_cocycle F (originalGradedPull_cocycle _ a ha)
        (originalGradedPull_cocycle _ b hb)
    · exact originalGradedNormalizedCross_cocycle X Y c d hc hd
  have h₃ : originalGradedCohomologous F
      (originalGradedCup F (A a b) (A c d)) (S (A u v)) :=
    originalGradedRawCross_cup_Koszul X Y a c b d ha hb hc hd
  have h₄ : originalGradedCohomologous F (A u v) (A u' v') :=
    originalGradedRawCross_cohomologous_of_pair X Y
      (originalGradedCohomologous_symm X (originalGradedNormalizedCup_cohomologous_raw X a c ha hc))
      (originalGradedCohomologous_symm Y (originalGradedNormalizedCup_cohomologous_raw Y b d hb hd))
      (originalGradedNormalizedCup_cocycle X a c ha hc) (originalGradedCup_cocycle Y hb hd)
  have h₅ : originalGradedCohomologous F (A u' v') (N u' v') :=
    originalGradedCohomologous_symm F (originalGradedNormalizedCross_cohomologous_raw X Y u' v'
      (originalGradedNormalizedCup_cocycle X a c ha hc) (originalGradedNormalizedCup_cocycle Y b d hb hd))
  exact originalGradedCohomologous_trans F h₁ <|
    originalGradedCohomologous_trans F h₂ <|
    originalGradedCohomologous_trans F h₃ <|
    originalGradedCohomologous_scale F _ (originalGradedCohomologous_trans F h₄ h₅)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_Te06_mixed_crosscup_Koszul (T : TopologyData d.disk)
    (hT : T.Conditions) (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (a b c e : OriginalGradedCochain Σ₀) (ha : originalGradedCocycle Σ₀ a)
    (hb : originalGradedCocycle Σ₀ b) (hc : originalGradedCocycle Σ₀ c)
    (he : originalGradedCocycle Σ₀ e) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    (∀ j, K.chainData.AW.f j = (actualAWChainMap Σ₀ Σ₀).f j) ∧
    originalGradedCohomologous (SurfaceProduct x d n S)
      (originalGradedNormalizedCup (SurfaceProduct x d n S)
        (originalGradedNormalizedCross Σ₀ Σ₀ a b)
        (originalGradedNormalizedCross Σ₀ Σ₀ c e))
      (originalGradedScale (SurfaceProduct x d n S) ((-1 : ℤ)^(b.1*c.1))
        (originalGradedNormalizedCross Σ₀ Σ₀ (originalGradedNormalizedCup Σ₀ a c)
          (originalGradedNormalizedCup Σ₀ b e))) := by
  exact ⟨fun _ => rfl, originalGradedCrossCup_Koszul Σ₀ Σ₀ a c b e ha hb hc he⟩

#print axioms originalGradedCrossCup_Koszul
#print axioms actual_original_Te06_mixed_crosscup_Koszul

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
