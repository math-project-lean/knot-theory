import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupMapRegularity

/-! # Genuine blowdown diffeomorphism on the actual nonexceptional open subsets -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- The actual complement of the zero vector, as an open submanifold. -/
def complexPairAway : TopologicalSpace.Opens (ℂ × ℂ) := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The actual complement of the exceptional fiber, with its inherited open atlas. -/
def localBlowupAway : TopologicalSpace.Opens LocalBlowup :=
  ⟨{x | localBlowdown x ≠ 0}, isOpen_ne.preimage localBlowdown_continuous⟩

/-- Both inverse identities and both smoothness statements have been proved
before constructing this diffeomorphism of the literal open subsets. -/
def localBlowdownDiffeomorph :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) localBlowupAway complexPairAway ∞ where
  toEquiv :=
    { toFun := fun x => ⟨localBlowdown x.val, x.property⟩
      invFun := fun z => ⟨localBlowdownInverse z.val, by
        change localBlowdown (localBlowdownInverse z.val) ≠ 0
        rw [localBlowdown_inverse z.val z.property]
        exact z.property⟩
      left_inv := fun x => Subtype.ext (localBlowdownInverse_blowdown x.val x.property)
      right_inv := fun z => Subtype.ext (localBlowdown_inverse z.val z.property) }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff complexPairAway _).mp
    exact localBlowdown_smooth.comp (contMDiff_subtype_val (U := localBlowupAway))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff localBlowupAway _).mp
    exact localBlowdownInverse_smoothOn.comp_contMDiff
      (contMDiff_subtype_val (U := complexPairAway)) (fun z => z.property)

@[simp] theorem localBlowdownDiffeomorph_val (x : localBlowupAway) :
    (localBlowdownDiffeomorph x).val = localBlowdown x.val := rfl

@[simp] theorem localBlowdownDiffeomorph_symm_val (z : complexPairAway) :
    (localBlowdownDiffeomorph.symm z).val = localBlowdownInverse z.val := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
