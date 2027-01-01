import SC28ComplexPairingCup

/-! Simultaneous finite reconstruction of two cap outputs and the FIRST
cup value on the same rational relative chain.  The construction only
uses its finite original simplex support and scalar coordinate maps. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open DG01 CurrentCoefficients P029SC28.ComplexCap
attribute [local instance] complexRatModule complexRatTower

theorem relative_finite_representation (P : TopPair.{0}) (z : (rationalRel P).X 4) :
    ∃ f : simplex P.right 4 →₀ ℚ,
      f.sum (fun s c => c • (rationalπ P 4).hom (qGenerator P.right 4 s)) = z := by
  letI := DG01.RationalCap.pairπ_epi P 4
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (rationalπ P 4)).mp inferInstance z
  obtain ⟨f, hf⟩ := finite_simplex_representation (TopCat.toSSet.obj P.right) DG01.coeff
    (ULift.up 1) (by intro r; refine ⟨r.down, ?_⟩; ext; simp) 4 w
  refine ⟨f, ?_⟩
  have h := (congrArg (rationalπ P 4).hom hf).trans hw
  simpa only [Finsupp.sum, map_sum, map_smul, simplexGenerator, qGenerator] using h

theorem capAt_finite_congr (P : TopPair.{0}) (z : (rationalRel P).X 4)
    (f : simplex P.right 4 →₀ ℚ)
    (hf : f.sum (fun s c => c • (rationalπ P 4).hom (qGenerator P.right 4 s)) = z)
    (a a' : QValueCochain P 2)
    (ha : ∀ s ∈ f.support, a.hom (frontTest P s) = a'.hom (frontTest P s)) :
    capAt P z a = capAt P z a' := by
  change capChain P a z = capChain P a' z
  rw [← hf]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [capChain_apply, capChain_apply, capAt_generator, capAt_generator]
  change f s • (a.hom (frontTest P s) • cGenerator P.right 2 (awFaces P.right 2 2 s).2) =
    f s • (a'.hom (frontTest P s) • cGenerator P.right 2 (awFaces P.right 2 2 s).2)
  rw [ha s hs]

theorem cupValue_finite_congr (P : TopPair.{0}) (z : (rationalRel P).X 4)
    (f : simplex P.right 4 →₀ ℚ)
    (hf : f.sum (fun s c => c • (rationalπ P 4).hom (qGenerator P.right 4 s)) = z)
    (a a' b b' : QValueCochain P 2)
    (ha : ∀ s ∈ f.support, a.hom (frontTest P s) = a'.hom (frontTest P s))
    (hb : ∀ s ∈ f.support, b.hom (backTest P s) = b'.hom (backTest P s)) :
    cupValue P z a b = cupValue P z a' b' := by
  change cupChain P a b z = cupChain P a' b' z
  rw [← hf]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [cupChain_apply, cupChain_apply, cupValue_generator, cupValue_generator, ha s hs, hb s hs]

theorem finite_reconstruction (P : TopPair.{0}) (z : (rationalRel P).X 4)
    (a b : QValueCochain P 2) :
    ∃ S : Finset ScalarIndex, ∀ U, S ⊆ U →
      capAt P z a = capAt P z (partialCochain P 2 a U) ∧
      capAt P z b = capAt P z (partialCochain P 2 b U) ∧
      cupValue P z (conjugateCochain P 2 a) b =
        cupValue P z (conjugateCochain P 2 (partialCochain P 2 a U))
          (partialCochain P 2 b U) := by
  classical
  obtain ⟨f, hf⟩ := relative_finite_representation P z
  let T := (f.support.image (frontTest P)) ∪ (f.support.image (backTest P))
  obtain ⟨SA, hA⟩ := exists_finite_coordinates a.hom T
  obtain ⟨SB, hB⟩ := exists_finite_coordinates b.hom T
  refine ⟨SA ∪ SB, ?_⟩
  intro U hU
  have hAU : SA ⊆ U := Finset.Subset.trans Finset.subset_union_left hU
  have hBU : SB ⊆ U := Finset.Subset.trans Finset.subset_union_right hU
  have hfront (s : simplex P.right 4) (hs : s ∈ f.support) : frontTest P s ∈ T :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
  have hback (s : simplex P.right 4) (hs : s ∈ f.support) : backTest P s ∈ T :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
  have ha (v : (rationalRel P).X 2) (hv : v ∈ T) :
      a.hom v = (partialCochain P 2 a U).hom v :=
    (hA U hAU v hv).symm
  have hb (v : (rationalRel P).X 2) (hv : v ∈ T) :
      b.hom v = (partialCochain P 2 b U).hom v :=
    (hB U hBU v hv).symm
  refine ⟨capAt_finite_congr P z f hf a _ (fun s hs => ha _ (hfront s hs)),
    capAt_finite_congr P z f hf b _ (fun s hs => hb _ (hfront s hs)), ?_⟩
  apply cupValue_finite_congr P z f hf
  · intro s hs
    exact congrArg star (ha _ (hfront s hs))
  · intro s hs
    exact hb _ (hback s hs)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
