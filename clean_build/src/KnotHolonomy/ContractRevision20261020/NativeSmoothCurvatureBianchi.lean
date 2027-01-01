import KnotHolonomy.ContractRevision20261020.NativePerturbedCurvatureSmoothness

/-! The second Bianchi identity for the SAME curvature representing the
original connection Aref+a. Genuine smooth original sections detect the
literal endomorphism equation. The resulting tensor identity uses the
original Dref and original fiber commutator, with no auxiliary connection,
curvature, gauge, or differentiability assumption on the curvature. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeCurvatureUniqueness

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Differentiating the original curvature action gives exactly the
original reference derivative plus the commutator with a. The local smooth
curvature contraction premise here is discharged in the Bianchi theorem. -/
theorem nativeCurvature_derivative_commutator
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (U V W : ASDConfiguration.VectorField (G := G))
    (hU : ASDConfiguration.SmoothVectorField U) (hV : ASDConfiguration.SmoothVectorField V)
    (hW : ASDConfiguration.SmoothVectorField W)
    (hUV : SmoothSection E J (fun q => F q ![U q,V q]))
    (s : OriginalSection E) (hs : SmoothOriginalSection E s) (q : ASDGeometry.Complement G) :
    let B := addToConnection E Aref.val.val a
    B (fun p => ASDClosedGraph.nativeCurvatureAction E B U V s p) q (W q) -
      ASDClosedGraph.nativeCurvatureAction E B U V (fun p => B s p (W p)) q =
      AdjointFiber.toEnd _
        (Dref.val (fun p => F p ![U p,V p]) q (W q) +
          actualCommutator (E.Fiber q) (a q (fun _ => W q)) (F q ![U q,V q])) (s q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  have hBs := originalPerturbedCovariantContraction_smooth E J Aref.val a ha s hs W hW
  have hR : (fun p => ASDClosedGraph.nativeCurvatureAction E
      (addToConnection E Aref.val.val a) U V s p) =
      (fun p => AdjointFiber.toEnd _ (F p ![U p,V p]) (s p)) := by
    funext p
    exact hF U V s hU hV hs p
  rw [hR, hF U V (fun p => addToConnection E Aref.val.val a s p (W p)) hU hV hBs q]
  exact (nativePerturbedAdjoint_action E J Aref Dref a
    (fun p => F p ![U p,V p]) hUV s hs q (W q)).symm

/-- Actual second Bianchi, entirely in the original bundle and connection.
The SAME F represents Aref+a and appears in all derivative, commutator,
and Lie bracket terms. Its needed regularity is proved from hF and hFref. -/
theorem nativePerturbedCurvature_bianchi
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F)
    (X Y Z : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hZ : ASDConfiguration.SmoothVectorField Z) (q : ASDGeometry.Complement G) :
    (Dref.val (fun p => F p ![Y p,Z p]) q (X q) +
        actualCommutator (E.Fiber q) (a q (fun _ => X q)) (F q ![Y q,Z q])) -
      (Dref.val (fun p => F p ![X p,Z p]) q (Y q) +
        actualCommutator (E.Fiber q) (a q (fun _ => Y q)) (F q ![X q,Z q])) +
      (Dref.val (fun p => F p ![X p,Y p]) q (Z q) +
        actualCommutator (E.Fiber q) (a q (fun _ => Z q)) (F q ![X q,Y q])) -
      F q ![_root_.VectorField.mlieBracket (𝓡 4) X Y q,Z q] +
      F q ![_root_.VectorField.mlieBracket (𝓡 4) X Z q,Y q] -
      F q ![_root_.VectorField.mlieBracket (𝓡 4) Y Z q,X q] = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hXY : ASDConfiguration.SmoothVectorField (_root_.VectorField.mlieBracket (𝓡 4) X Y) :=
    (smoothLieBracket (⟨X,hX⟩ : SmoothField (G := G)) (⟨Y,hY⟩ : SmoothField (G := G))).contMDiff
  have hXZ : ASDConfiguration.SmoothVectorField (_root_.VectorField.mlieBracket (𝓡 4) X Z) :=
    (smoothLieBracket (⟨X,hX⟩ : SmoothField (G := G)) (⟨Z,hZ⟩ : SmoothField (G := G))).contMDiff
  have hYZ : ASDConfiguration.SmoothVectorField (_root_.VectorField.mlieBracket (𝓡 4) Y Z) :=
    (smoothLieBracket (⟨Y,hY⟩ : SmoothField (G := G)) (⟨Z,hZ⟩ : SmoothField (G := G))).contMDiff
  have hFYZ := originalPerturbedCurvature_contraction_smooth E J Aref Dref a ha
    Fref F hFref hF Y Z hY hZ
  have hFXZ := originalPerturbedCurvature_contraction_smooth E J Aref Dref a ha
    Fref F hFref hF X Z hX hZ
  have hFXY := originalPerturbedCurvature_contraction_smooth E J Aref Dref a ha
    Fref F hFref hF X Y hX hY
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s₀
  obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_value_exists E q s₀
  have h := nativePerturbedCartan_bianchi_action E J Aref.val a ha X Y Z hX hY hZ s hs q
  dsimp only at h
  rw [nativeCurvature_derivative_commutator E J Aref Dref a ha F hF Y Z X hY hZ hX hFYZ s hs q,
    nativeCurvature_derivative_commutator E J Aref Dref a ha F hF X Z Y hX hZ hY hFXZ s hs q,
    nativeCurvature_derivative_commutator E J Aref Dref a ha F hF X Y Z hX hY hZ hFXY s hs q,
    hF (_root_.VectorField.mlieBracket (𝓡 4) X Y) Z s hXY hZ hs q,
    hF (_root_.VectorField.mlieBracket (𝓡 4) X Z) Y s hXZ hY hs q,
    hF (_root_.VectorField.mlieBracket (𝓡 4) Y Z) X s hYZ hX hs q] at h
  rw [hsq] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
