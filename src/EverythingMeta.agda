{-# OPTIONS --two-level --without-K #-}

-- The whole development.  The modules listed here use two-level type
-- theory; the flag --two-level spreads to every module that imports one
-- that has it, so the others are kept apart, in Everything.
module EverythingMeta where

import Everything

-- Axioms. The four postulates, and the few definitions needed to state them:
-- function extensionality and univalence, the parametricity axiom, and
-- function extensionality for outer equality.
import Cayley.Axioms.OuterEquality
import Cayley.Axioms.OuterFunext

-- LowLevels/Cells. K₄, K₅, and K₆ computed by hand from the Cayley
-- translation, and their facets.
import Cayley.LowLevels.Cells.Bracketings

-- Correctness. The first metatheorem. `Main` states and proves correctness
-- at every level.
import Cayley.Correctness.Main

-- Correctness/Syntax. The outer language, its conversions, its relational
-- model, and identity extension.
import Cayley.Correctness.Syntax.Base
import Cayley.Correctness.Syntax.Conversions
import Cayley.Correctness.Syntax.RelationalModel
import Cayley.Correctness.Syntax.IdentityExtensionGeneric
import Cayley.Correctness.Syntax.IdentityExtension
import Cayley.Correctness.Syntax.IdentityExtensionStatements

-- Correctness/Translation. The Cayley translation of the outer language, and
-- the tower of cells it generates.
import Cayley.Correctness.Translation.Generic
import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.ConversionLemmas
import Cayley.Correctness.Translation.Kernel
import Cayley.Correctness.Translation.Composition
import Cayley.Correctness.Translation.Lambda
import Cayley.Correctness.Translation.TypeNaturality
import Cayley.Correctness.Translation.JBeta
import Cayley.Correctness.Translation.JNaturality
import Cayley.Correctness.Translation.Translation
import Cayley.Correctness.Translation.CanonicalSubstitution
import Cayley.Correctness.Translation.CellShapes
import Cayley.Correctness.Translation.JExtension
import Cayley.Correctness.Translation.PulledBackTelescope
import Cayley.Correctness.Translation.SingletonChain
import Cayley.Correctness.Translation.JExtensionBase
import Cayley.Correctness.Translation.TelescopeToChain
import Cayley.Correctness.Translation.Application
import Cayley.Correctness.Translation.ApplicationNaturality
import Cayley.Correctness.Translation.CellExtension
import Cayley.Correctness.Translation.Tower
import Cayley.Correctness.Translation.CanonicalPoint
import Cayley.Correctness.Translation.Levels

-- Correctness/Evaluation. What the translated cells mean: the evaluation
-- relation, and the evaluation half of the step.
import Cayley.Correctness.Evaluation.ApComposition
import Cayley.Correctness.Evaluation.StrictLifts
import Cayley.Correctness.Evaluation.K4Template
import Cayley.Correctness.Evaluation.Generic
import Cayley.Correctness.Evaluation.GenericConstructors
import Cayley.Correctness.Evaluation.OuterFunext
import Cayley.Correctness.Evaluation.RelationalGeneric
import Cayley.Correctness.Evaluation.GenericJ
import Cayley.Correctness.Evaluation.RelationalIdentityType
import Cayley.Correctness.Evaluation.Chaining
import Cayley.Correctness.Evaluation.StrictUniqueness
import Cayley.Correctness.Evaluation.EvaluationRelationBase
import Cayley.Correctness.Evaluation.GenericApplication
import Cayley.Correctness.Evaluation.CellExtension
import Cayley.Correctness.Evaluation.EvaluationRelation
import Cayley.Correctness.Evaluation.Correspondences
import Cayley.Correctness.Evaluation.IdentityTowers
import Cayley.Correctness.Evaluation.CellTypes
import Cayley.Correctness.Evaluation.Restriction
import Cayley.Correctness.Evaluation.ExplicitTower
import Cayley.Correctness.Evaluation.JBeta
import Cayley.Correctness.Evaluation.TelescopeBeta
import Cayley.Correctness.Evaluation.JBetaRestricted
import Cayley.Correctness.Evaluation.NextLevel

-- Correctness/NormalForms. Interpretation at the collage commutes with
-- normal forms.
import Cayley.Correctness.NormalForms.Types
import Cayley.Correctness.NormalForms.J
import Cayley.Correctness.NormalForms.Lambda
import Cayley.Correctness.NormalForms.Terms
import Cayley.Correctness.NormalForms.Collage
import Cayley.Correctness.NormalForms.Interface
import Cayley.Correctness.NormalForms.Model
import Cayley.Correctness.NormalForms.Statement
import Cayley.Correctness.NormalForms.GlueEvidence
import Cayley.Correctness.NormalForms.Main

-- Correctness/Induction. The interface that the induction carries, its base
-- case, its step, and the assembly.
import Cayley.Correctness.Induction.DependentHoms
import Cayley.Correctness.Induction.Interface
import Cayley.Correctness.Induction.BaseCase
import Cayley.Correctness.Induction.CylinderLemma
import Cayley.Correctness.Induction.Assembly
import Cayley.Correctness.Induction.CoreLemma
import Cayley.Correctness.Induction.NextLevel
import Cayley.Correctness.Induction.ClauseCompatibility

-- Correctness/K5. A check: the tower's K₅, interpreted, is the K₅ computed
-- by hand. The main theorem does not use it.
import Cayley.Correctness.K5.Step03
import Cayley.Correctness.K5.Step02
import Cayley.Correctness.K5.Step04
import Cayley.Correctness.K5.Step09
import Cayley.Correctness.K5.Step05
import Cayley.Correctness.K5.Step10
import Cayley.Correctness.K5.Step01
import Cayley.Correctness.K5.Step07
import Cayley.Correctness.K5.Step17
import Cayley.Correctness.K5.Step14
import Cayley.Correctness.K5.Step22
import Cayley.Correctness.K5.Cells
import Cayley.Correctness.K5.Step15
import Cayley.Correctness.K5.K4
import Cayley.Correctness.K5.Step16
import Cayley.Correctness.K5.Step06
import Cayley.Correctness.K5.Step11
import Cayley.Correctness.K5.Step18
import Cayley.Correctness.K5.Step08
import Cayley.Correctness.K5.Step12
import Cayley.Correctness.K5.Step20
import Cayley.Correctness.K5.Step21
import Cayley.Correctness.K5.Step23
import Cayley.Correctness.K5.Step26
import Cayley.Correctness.K5.Step37
import Cayley.Correctness.K5.Step13
import Cayley.Correctness.K5.Step19
import Cayley.Correctness.K5.Step24
import Cayley.Correctness.K5.Step27
import Cayley.Correctness.K5.Step29
import Cayley.Correctness.K5.Step31
import Cayley.Correctness.K5.Step25
import Cayley.Correctness.K5.Step28
import Cayley.Correctness.K5.Step30
import Cayley.Correctness.K5.Step32
import Cayley.Correctness.K5.Step33
import Cayley.Correctness.K5.Step35
import Cayley.Correctness.K5.Step34
import Cayley.Correctness.K5.Step36
import Cayley.Correctness.K5.Main

-- Comparison. The second metatheorem. `Main` states and proves SST≤ N ≃ Dep≤
-- N for every N.
import Cayley.Comparison.Main

-- Comparison/DependentSide. Thinnings, and the dependent tower Dep≤ N in
-- every degree.
import Cayley.Comparison.DependentSide.Tower
import Cayley.Comparison.DependentSide.ThinningProducts

-- Comparison/CayleySide. SST≤ N in every degree, rewritten as pointwise
-- data.
import Cayley.Comparison.CayleySide.RestrictionLemmas
import Cayley.Comparison.CayleySide.LetterContraction
import Cayley.Comparison.CayleySide.PointwiseGeneric
import Cayley.Comparison.CayleySide.PointwiseCells
import Cayley.Comparison.CayleySide.SetValuedCoordinates
import Cayley.Comparison.CayleySide.PointwiseSquare
import Cayley.Comparison.CayleySide.Main

-- Comparison/LowDegrees. The comparison by hand for N ≤ 4. `Main` shows that
-- the every-degree tower agrees with the explicit ones.
import Cayley.Comparison.LowDegrees.Main

-- Comparison/Support. The free-face property, and which cells each datum
-- actually reads.
import Cayley.Comparison.Support.FreeFaceGeneric
import Cayley.Comparison.Support.FreeFaceIdentityType
import Cayley.Comparison.Support.SingletonChain
import Cayley.Comparison.Support.ChainMap
import Cayley.Comparison.Support.WordLambda
import Cayley.Comparison.Support.Telescope
import Cayley.Comparison.Support.BodyHeads
import Cayley.Comparison.Support.CanonicalSubstitution
import Cayley.Comparison.Support.CanonicalSubstitutionBase
import Cayley.Comparison.Support.CellExtension
import Cayley.Comparison.Support.Factorisation
import Cayley.Comparison.Support.FreeFaceProperty
import Cayley.Comparison.Support.RootedWords

-- Comparison/Support/LevelZero. The same at the lowest level, where the
-- associator needs separate treatment.
import Cayley.Comparison.Support.LevelZero.Paths
import Cayley.Comparison.Support.LevelZero.Template
import Cayley.Comparison.Support.LevelZero.Body
import Cayley.Comparison.Support.LevelZero.Ends
import Cayley.Comparison.Support.LevelZero.Statement
import Cayley.Comparison.Support.LevelZero.TransportGeneric
import Cayley.Comparison.Support.LevelZero.Transport

-- Comparison/Assembly. The induction on N over an interface: peeling off the
-- top simplices, and splitting a cone face by face.
import Cayley.Comparison.Assembly.Peeling
import Cayley.Comparison.Assembly.PeelingLastLevel
import Cayley.Comparison.Assembly.PeelingPerIndex
import Cayley.Comparison.Assembly.PeelingTails
import Cayley.Comparison.Assembly.Interface
import Cayley.Comparison.Assembly.Degrees01
import Cayley.Comparison.Assembly.Layers
import Cayley.Comparison.Assembly.SupportForms
import Cayley.Comparison.Assembly.PeelingLevel
import Cayley.Comparison.Assembly.SlotForms
import Cayley.Comparison.Assembly.PeelingInstance
import Cayley.Comparison.Assembly.Labels
import Cayley.Comparison.Assembly.SecondObject
import Cayley.Comparison.Assembly.Cones
import Cayley.Comparison.Assembly.FaceModels
import Cayley.Comparison.Assembly.ConePeeling
import Cayley.Comparison.Assembly.PeelingHypotheses
import Cayley.Comparison.Assembly.ConeSplit
import Cayley.Comparison.Assembly.FaceRelation
import Cayley.Comparison.Assembly.PeelingStep
import Cayley.Comparison.Assembly.TowerHypotheses
import Cayley.Comparison.Assembly.LayeredRelation
import Cayley.Comparison.Assembly.PeelingStepInstance
import Cayley.Comparison.Assembly.ConeStepBase
import Cayley.Comparison.Assembly.ConeStep
import Cayley.Comparison.Assembly.LayeredCones
import Cayley.Comparison.Assembly.LayeredRelationWhole
import Cayley.Comparison.Assembly.LayeredRelationInstance
import Cayley.Comparison.Assembly.ConeStepFields

-- Comparison/Assembly/Joint. Degree 2, where the explicit low degrees meet
-- the general step.
import Cayley.Comparison.Assembly.Joint.Step01
import Cayley.Comparison.Assembly.Joint.Step02
import Cayley.Comparison.Assembly.Joint.Step03
import Cayley.Comparison.Assembly.Joint.Step04
import Cayley.Comparison.Assembly.Joint.Square
import Cayley.Comparison.Assembly.Joint.FaceModel
import Cayley.Comparison.Assembly.Joint.Peeling
import Cayley.Comparison.Assembly.Joint.FreeFace
import Cayley.Comparison.Assembly.Joint.LowerCone
import Cayley.Comparison.Assembly.Joint.Split
import Cayley.Comparison.Assembly.Joint.Tower
import Cayley.Comparison.Assembly.Joint.LayeredRelation
import Cayley.Comparison.Assembly.Joint.Step05
import Cayley.Comparison.Assembly.Joint.Step06
import Cayley.Comparison.Assembly.Joint.Step09
import Cayley.Comparison.Assembly.Joint.Step07
import Cayley.Comparison.Assembly.Joint.Step08
import Cayley.Comparison.Assembly.Joint.Step10
import Cayley.Comparison.Assembly.Joint.Main

-- Comparison/Assembly/Tower. The comparison in every degree, over the four
-- kinds of hypotheses still to be proved at that point.
import Cayley.Comparison.Assembly.Tower.Comparison
import Cayley.Comparison.Assembly.Tower.Inputs
import Cayley.Comparison.Assembly.Tower.OverInputs
import Cayley.Comparison.Assembly.Tower.InputsBuilt
import Cayley.Comparison.Assembly.Tower.OverHypotheses
import Cayley.Comparison.Assembly.Tower.Main

-- Comparison/FreeFace. Hypothesis (H1): each cell through a face contains
-- the matching cell of the smaller cone exactly once, as a free face.
import Cayley.Comparison.FreeFace.Statement
import Cayley.Comparison.FreeFace.RootSplit
import Cayley.Comparison.FreeFace.LevelStep
import Cayley.Comparison.FreeFace.Slots
import Cayley.Comparison.FreeFace.PathsLayer
import Cayley.Comparison.FreeFace.OverParts
import Cayley.Comparison.FreeFace.Cells
import Cayley.Comparison.FreeFace.Main

-- Comparison/FreeFace/Generic. (H1) at the cells, for any level: reading a
-- cell at a canonical word.
import Cayley.Comparison.FreeFace.Generic.Step05
import Cayley.Comparison.FreeFace.Generic.Step09
import Cayley.Comparison.FreeFace.Generic.Step01
import Cayley.Comparison.FreeFace.Generic.Step02
import Cayley.Comparison.FreeFace.Generic.Step03
import Cayley.Comparison.FreeFace.Generic.Step04
import Cayley.Comparison.FreeFace.Generic.Step06
import Cayley.Comparison.FreeFace.Generic.Step07
import Cayley.Comparison.FreeFace.Generic.Step08

-- Comparison/FreeFace/Word. (H1) at a single word, at the levels above 0.
import Cayley.Comparison.FreeFace.Word.Step05
import Cayley.Comparison.FreeFace.Word.Step01
import Cayley.Comparison.FreeFace.Word.Step02
import Cayley.Comparison.FreeFace.Word.Step03
import Cayley.Comparison.FreeFace.Word.Step04
import Cayley.Comparison.FreeFace.Word.Step06
import Cayley.Comparison.FreeFace.Word.Step07
import Cayley.Comparison.FreeFace.Word.Step08

-- Comparison/FreeFace/LevelZero. (H1) at level 0.
import Cayley.Comparison.FreeFace.LevelZero.Step08
import Cayley.Comparison.FreeFace.LevelZero.Step02
import Cayley.Comparison.FreeFace.LevelZero.Step17
import Cayley.Comparison.FreeFace.LevelZero.Step03
import Cayley.Comparison.FreeFace.LevelZero.Step04
import Cayley.Comparison.FreeFace.LevelZero.Step05
import Cayley.Comparison.FreeFace.LevelZero.Step06
import Cayley.Comparison.FreeFace.LevelZero.Step09
import Cayley.Comparison.FreeFace.LevelZero.Step10
import Cayley.Comparison.FreeFace.LevelZero.Step11
import Cayley.Comparison.FreeFace.LevelZero.Step13
import Cayley.Comparison.FreeFace.LevelZero.Step12
import Cayley.Comparison.FreeFace.LevelZero.Step16
import Cayley.Comparison.FreeFace.LevelZero.Step01
import Cayley.Comparison.FreeFace.LevelZero.Step07
import Cayley.Comparison.FreeFace.LevelZero.Step14
import Cayley.Comparison.FreeFace.LevelZero.Step18
import Cayley.Comparison.FreeFace.LevelZero.Step19
import Cayley.Comparison.FreeFace.LevelZero.Step22
import Cayley.Comparison.FreeFace.LevelZero.Step15
import Cayley.Comparison.FreeFace.LevelZero.Step20
import Cayley.Comparison.FreeFace.LevelZero.Step21
import Cayley.Comparison.FreeFace.LevelZero.Step23
import Cayley.Comparison.FreeFace.LevelZero.Step24

-- Comparison/Naturality. The interpretation of the language is natural in
-- the type of objects.
import Cayley.Comparison.Naturality.Relation
import Cayley.Comparison.Naturality.IdentityTowers

-- Comparison/Naturality/Triangles. Naturality along a composite of two maps
-- is the composite of the naturalities.
import Cayley.Comparison.Naturality.Triangles.Generic
import Cayley.Comparison.Naturality.Triangles.J
import Cayley.Comparison.Naturality.Triangles.Objects
import Cayley.Comparison.Naturality.Triangles.Pi
import Cayley.Comparison.Naturality.Triangles.JNaturality
import Cayley.Comparison.Naturality.Triangles.Letters
import Cayley.Comparison.Naturality.Triangles.Main

-- Comparison/Naturality/Elements. Pointwise cells are cells of the
-- interpretation over the category of elements.
import Cayley.Comparison.Naturality.Elements.Generic
import Cayley.Comparison.Naturality.Elements.Graph
import Cayley.Comparison.Naturality.Elements.J
import Cayley.Comparison.Naturality.Elements.SigmaOverProposition
import Cayley.Comparison.Naturality.Elements.Relation
import Cayley.Comparison.Naturality.Elements.IdentityTowers
import Cayley.Comparison.Naturality.Elements.Main

-- Comparison/Naturality/RestParts. Hypothesis (R1): the part of a cone that
-- does not involve the top object is the smaller cone.
import Cayley.Comparison.Naturality.RestParts.FiniteProducts
import Cayley.Comparison.Naturality.RestParts.LastLevel
import Cayley.Comparison.Naturality.RestParts.Words
import Cayley.Comparison.Naturality.RestParts.FaceWords
import Cayley.Comparison.Naturality.RestParts.PointwiseCells
import Cayley.Comparison.Naturality.RestParts.Spelling
import Cayley.Comparison.Naturality.RestParts.FaceTower
import Cayley.Comparison.Naturality.RestParts.Tower
import Cayley.Comparison.Naturality.RestParts.ConeRest
import Cayley.Comparison.Naturality.RestParts.FaceInstance
import Cayley.Comparison.Naturality.RestParts.FaceMain
import Cayley.Comparison.Naturality.RestParts.Main

-- Comparison/Naturality/Squares. Squares of naturality relations, and
-- dividing one relation by another.
import Cayley.Comparison.Naturality.Squares.IdentityTowers
import Cayley.Comparison.Naturality.Squares.Composites
import Cayley.Comparison.Naturality.Squares.ConeRestriction
import Cayley.Comparison.Naturality.Squares.Division
import Cayley.Comparison.Naturality.Squares.RestWords
import Cayley.Comparison.Naturality.Squares.RestLevel
import Cayley.Comparison.Naturality.Squares.Letters
import Cayley.Comparison.Naturality.Squares.Models

-- Comparison/Naturality/TopParts. Hypothesis (R2): the part at the top
-- object is a product over the top simplices.
import Cayley.Comparison.Naturality.TopParts.CounitCoherence
import Cayley.Comparison.Naturality.TopParts.PeelingCoherence
import Cayley.Comparison.Naturality.TopParts.JointBigSide
import Cayley.Comparison.Naturality.TopParts.Relocation
import Cayley.Comparison.Naturality.TopParts.Inclusion
import Cayley.Comparison.Naturality.TopParts.Joint
import Cayley.Comparison.Naturality.TopParts.TowerRelocation
import Cayley.Comparison.Naturality.TopParts.Triangle
import Cayley.Comparison.Naturality.TopParts.Words
import Cayley.Comparison.Naturality.TopParts.Level
import Cayley.Comparison.Naturality.TopParts.Invariant
import Cayley.Comparison.Naturality.TopParts.Tower
import Cayley.Comparison.Naturality.TopParts.Main

-- Comparison/Naturality/SecondPeel. (R1) for the second peel, and the split
-- hypotheses with everything but the cube filled in.
import Cayley.Comparison.Naturality.SecondPeel.BigTower
import Cayley.Comparison.Naturality.SecondPeel.Relocation
import Cayley.Comparison.Naturality.SecondPeel.CanonicalEnds
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower
import Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses
import Cayley.Comparison.Naturality.SecondPeel.SplitHypothesesInstance
import Cayley.Comparison.Naturality.SecondPeel.Main

-- Comparison/Model. A model of the language in diagrams over the faces of a
-- simplex: contexts, types, terms, Π, identity types, and J.
import Cayley.Comparison.Model.JUpToEquality
import Cayley.Comparison.Model.OuterPairs
import Cayley.Comparison.Model.OuterTransport
import Cayley.Comparison.Model.JOnTuples
import Cayley.Comparison.Model.OuterSigma
import Cayley.Comparison.Model.Contexts
import Cayley.Comparison.Model.Terms
import Cayley.Comparison.Model.Pi
import Cayley.Comparison.Model.Reindexing
import Cayley.Comparison.Model.ObjectBinders
import Cayley.Comparison.Model.SectionMaps
import Cayley.Comparison.Model.MapComposition
import Cayley.Comparison.Model.IdentityLayers
import Cayley.Comparison.Model.BasedPaths
import Cayley.Comparison.Model.IdentityTypes
import Cayley.Comparison.Model.JPieces
import Cayley.Comparison.Model.Lambda
import Cayley.Comparison.Model.JTriangles
import Cayley.Comparison.Model.Reflexivity
import Cayley.Comparison.Model.Substitution
import Cayley.Comparison.Model.J
import Cayley.Comparison.Model.ObjectPairing
import Cayley.Comparison.Model.Clauses
import Cayley.Comparison.Model.ClausesObjects

-- Comparison/Model/Conversions. The model respects every conversion of the
-- language.
import Cayley.Comparison.Model.Conversions.Base
import Cayley.Comparison.Model.Conversions.Relations
import Cayley.Comparison.Model.Conversions.Step19
import Cayley.Comparison.Model.Conversions.Step01
import Cayley.Comparison.Model.Conversions.Step07
import Cayley.Comparison.Model.Conversions.Step24
import Cayley.Comparison.Model.Conversions.Step02
import Cayley.Comparison.Model.Conversions.Step08
import Cayley.Comparison.Model.Conversions.Step11
import Cayley.Comparison.Model.Conversions.Step33
import Cayley.Comparison.Model.Conversions.Step03
import Cayley.Comparison.Model.Conversions.Step09
import Cayley.Comparison.Model.Conversions.Step25
import Cayley.Comparison.Model.Conversions.Step04
import Cayley.Comparison.Model.Conversions.Step10
import Cayley.Comparison.Model.Conversions.Step26
import Cayley.Comparison.Model.Conversions.Step05
import Cayley.Comparison.Model.Conversions.Step20
import Cayley.Comparison.Model.Conversions.Step27
import Cayley.Comparison.Model.Conversions.Step30
import Cayley.Comparison.Model.Conversions.Step06
import Cayley.Comparison.Model.Conversions.Step12
import Cayley.Comparison.Model.Conversions.Step21
import Cayley.Comparison.Model.Conversions.Step28
import Cayley.Comparison.Model.Conversions.Step32
import Cayley.Comparison.Model.Conversions.Step13
import Cayley.Comparison.Model.Conversions.Step22
import Cayley.Comparison.Model.Conversions.Step29
import Cayley.Comparison.Model.Conversions.Step31
import Cayley.Comparison.Model.Conversions.Interface
import Cayley.Comparison.Model.Conversions.Step14
import Cayley.Comparison.Model.Conversions.Step23
import Cayley.Comparison.Model.Conversions.Step15
import Cayley.Comparison.Model.Conversions.Step34
import Cayley.Comparison.Model.Conversions.Step35
import Cayley.Comparison.Model.Conversions.Step16
import Cayley.Comparison.Model.Conversions.Step17
import Cayley.Comparison.Model.Conversions.Step18
import Cayley.Comparison.Model.Conversions.Step36
import Cayley.Comparison.Model.Conversions.Main

-- Comparison/Model/Interpretation. The interpretation of the language in the
-- model.
import Cayley.Comparison.Model.Interpretation.Base
import Cayley.Comparison.Model.Interpretation.Composition

-- Comparison/Model/Uniqueness. A cell in the model is determined by its
-- restriction to a smaller face.
import Cayley.Comparison.Model.Uniqueness.Statement
import Cayley.Comparison.Model.Uniqueness.Step01
import Cayley.Comparison.Model.Uniqueness.Step02
import Cayley.Comparison.Model.Uniqueness.Step03
import Cayley.Comparison.Model.Uniqueness.Step04
import Cayley.Comparison.Model.Uniqueness.Step07
import Cayley.Comparison.Model.Uniqueness.Step09
import Cayley.Comparison.Model.Uniqueness.Step10
import Cayley.Comparison.Model.Uniqueness.Step11
import Cayley.Comparison.Model.Uniqueness.Step05
import Cayley.Comparison.Model.Uniqueness.Step06
import Cayley.Comparison.Model.Uniqueness.Step08
import Cayley.Comparison.Model.Uniqueness.Main

-- Comparison/Model/Nerve. The nerve of a chain of maps, as a type in the
-- model.
import Cayley.Comparison.Model.Nerve.Coercions
import Cayley.Comparison.Model.Nerve.Base
import Cayley.Comparison.Model.Nerve.FaceLemmas
import Cayley.Comparison.Model.Nerve.Uniqueness
import Cayley.Comparison.Model.Nerve.Chains

-- Comparison/Model/Letters. The type of arrows in the model, over a chain of
-- graphs.
import Cayley.Comparison.Model.Letters.Base
import Cayley.Comparison.Model.Letters.Edges

-- Comparison/Model/Letters/Uniqueness. Uniqueness for the types of objects
-- and arrows: the value at the first vertex determines the rest.
import Cayley.Comparison.Model.Letters.Uniqueness.Step01
import Cayley.Comparison.Model.Letters.Uniqueness.Step02
import Cayley.Comparison.Model.Letters.Uniqueness.Step03
import Cayley.Comparison.Model.Letters.Uniqueness.Step04
import Cayley.Comparison.Model.Letters.Uniqueness.Step05

-- Comparison/Model/Letters/Strict. Arrows over a strictly commuting chain of
-- maps.
import Cayley.Comparison.Model.Letters.Strict.CanonicalSections
import Cayley.Comparison.Model.Letters.Strict.Step01
import Cayley.Comparison.Model.Letters.Strict.Step02
import Cayley.Comparison.Model.Letters.Strict.HigherLevels
import Cayley.Comparison.Model.Letters.Strict.Step03
import Cayley.Comparison.Model.Letters.Strict.Step04
import Cayley.Comparison.Model.Letters.Strict.Main

-- Comparison/Model/Letters/Graphs. Arrows over a chain of graphs with
-- composition.
import Cayley.Comparison.Model.Letters.Graphs.Step01
import Cayley.Comparison.Model.Letters.Graphs.Step02
import Cayley.Comparison.Model.Letters.Graphs.Chains
import Cayley.Comparison.Model.Letters.Graphs.Step03
import Cayley.Comparison.Model.Letters.Graphs.Step04
import Cayley.Comparison.Model.Letters.Graphs.Main

-- Comparison/Model/Letters/Composition. Composition of arrows in the model.
import Cayley.Comparison.Model.Letters.Composition.Step04
import Cayley.Comparison.Model.Letters.Composition.Step01
import Cayley.Comparison.Model.Letters.Composition.Section
import Cayley.Comparison.Model.Letters.Composition.Step02
import Cayley.Comparison.Model.Letters.Composition.Step03
import Cayley.Comparison.Model.Letters.Composition.Step05
import Cayley.Comparison.Model.Letters.Composition.Main

-- Comparison/Model/Triangle. At a triangle, the model is the ternary
-- naturality relation.
import Cayley.Comparison.Model.Triangle.Generic
import Cayley.Comparison.Model.Triangle.Step12
import Cayley.Comparison.Model.Triangle.Step20
import Cayley.Comparison.Model.Triangle.Model
import Cayley.Comparison.Model.Triangle.EdgeStatement
import Cayley.Comparison.Model.Triangle.Statement
import Cayley.Comparison.Model.Triangle.Step02
import Cayley.Comparison.Model.Triangle.Step03
import Cayley.Comparison.Model.Triangle.Step25
import Cayley.Comparison.Model.Triangle.Step01
import Cayley.Comparison.Model.Triangle.Step04
import Cayley.Comparison.Model.Triangle.Step06
import Cayley.Comparison.Model.Triangle.Step09
import Cayley.Comparison.Model.Triangle.Step10
import Cayley.Comparison.Model.Triangle.Step18
import Cayley.Comparison.Model.Triangle.Step19
import Cayley.Comparison.Model.Triangle.Step23
import Cayley.Comparison.Model.Triangle.Step26
import Cayley.Comparison.Model.Triangle.Step05
import Cayley.Comparison.Model.Triangle.Step07
import Cayley.Comparison.Model.Triangle.Step11
import Cayley.Comparison.Model.Triangle.Step13
import Cayley.Comparison.Model.Triangle.Step16
import Cayley.Comparison.Model.Triangle.Step21
import Cayley.Comparison.Model.Triangle.Step27
import Cayley.Comparison.Model.Triangle.Step08
import Cayley.Comparison.Model.Triangle.Step14
import Cayley.Comparison.Model.Triangle.Step17
import Cayley.Comparison.Model.Triangle.Step22
import Cayley.Comparison.Model.Triangle.Step28
import Cayley.Comparison.Model.Triangle.Step15
import Cayley.Comparison.Model.Triangle.Step24
import Cayley.Comparison.Model.Triangle.Step29
import Cayley.Comparison.Model.Triangle.Step30
import Cayley.Comparison.Model.Triangle.Step35
import Cayley.Comparison.Model.Triangle.Step31
import Cayley.Comparison.Model.Triangle.Step32
import Cayley.Comparison.Model.Triangle.Step34
import Cayley.Comparison.Model.Triangle.Step33
import Cayley.Comparison.Model.Triangle.Main

-- Comparison/Model/Letters/TriangleComposition. The composition hypotheses
-- of `Model/Triangle`, checked for the actual composition.
import Cayley.Comparison.Model.Letters.TriangleComposition.Step02
import Cayley.Comparison.Model.Letters.TriangleComposition.Step03
import Cayley.Comparison.Model.Letters.TriangleComposition.Step01
import Cayley.Comparison.Model.Letters.TriangleComposition.Step04
import Cayley.Comparison.Model.Letters.TriangleComposition.Step06
import Cayley.Comparison.Model.Letters.TriangleComposition.Step05
import Cayley.Comparison.Model.Letters.TriangleComposition.Step07
import Cayley.Comparison.Model.Letters.TriangleComposition.Step08
import Cayley.Comparison.Model.Letters.TriangleComposition.Step09
import Cayley.Comparison.Model.Letters.TriangleComposition.Main

-- Comparison/Model/Letters/Transfer. Composition over a chain of three maps,
-- above level 3.
import Cayley.Comparison.Model.Letters.Transfer.Step10
import Cayley.Comparison.Model.Letters.Transfer.Step07
import Cayley.Comparison.Model.Letters.Transfer.Step11
import Cayley.Comparison.Model.Letters.Transfer.Step04
import Cayley.Comparison.Model.Letters.Transfer.Step09
import Cayley.Comparison.Model.Letters.Transfer.Step01
import Cayley.Comparison.Model.Letters.Transfer.Step02
import Cayley.Comparison.Model.Letters.Transfer.Step05
import Cayley.Comparison.Model.Letters.Transfer.Step08
import Cayley.Comparison.Model.Letters.Transfer.Step12
import Cayley.Comparison.Model.Letters.Transfer.Step03
import Cayley.Comparison.Model.Letters.Transfer.Step13
import Cayley.Comparison.Model.Letters.Transfer.Step06
import Cayley.Comparison.Model.Letters.Transfer.Step14
import Cayley.Comparison.Model.Letters.Transfer.Main

-- Comparison/Model/FaceRestriction. Restricting the model to a face of a
-- tetrahedron gives the model of that face.
import Cayley.Comparison.Model.FaceRestriction.Restriction
import Cayley.Comparison.Model.FaceRestriction.Step03
import Cayley.Comparison.Model.FaceRestriction.Step11
import Cayley.Comparison.Model.FaceRestriction.Step17
import Cayley.Comparison.Model.FaceRestriction.Step18
import Cayley.Comparison.Model.FaceRestriction.Step01
import Cayley.Comparison.Model.FaceRestriction.Step02
import Cayley.Comparison.Model.FaceRestriction.Step20
import Cayley.Comparison.Model.FaceRestriction.Step04
import Cayley.Comparison.Model.FaceRestriction.Step19
import Cayley.Comparison.Model.FaceRestriction.Step21
import Cayley.Comparison.Model.FaceRestriction.Step36
import Cayley.Comparison.Model.FaceRestriction.Step37
import Cayley.Comparison.Model.FaceRestriction.Step27
import Cayley.Comparison.Model.FaceRestriction.Step39
import Cayley.Comparison.Model.FaceRestriction.Step40
import Cayley.Comparison.Model.FaceRestriction.Step16
import Cayley.Comparison.Model.FaceRestriction.Step31
import Cayley.Comparison.Model.FaceRestriction.Step05
import Cayley.Comparison.Model.FaceRestriction.Step34
import Cayley.Comparison.Model.FaceRestriction.Step06
import Cayley.Comparison.Model.FaceRestriction.Step51
import Cayley.Comparison.Model.FaceRestriction.Step74
import Cayley.Comparison.Model.FaceRestriction.Step07
import Cayley.Comparison.Model.FaceRestriction.Step22
import Cayley.Comparison.Model.FaceRestriction.Step43
import Cayley.Comparison.Model.FaceRestriction.Step08
import Cayley.Comparison.Model.FaceRestriction.Step12
import Cayley.Comparison.Model.FaceRestriction.Step23
import Cayley.Comparison.Model.FaceRestriction.Step38
import Cayley.Comparison.Model.FaceRestriction.Step44
import Cayley.Comparison.Model.FaceRestriction.Step77
import Cayley.Comparison.Model.FaceRestriction.Step10
import Cayley.Comparison.Model.FaceRestriction.Step41
import Cayley.Comparison.Model.FaceRestriction.Step46
import Cayley.Comparison.Model.FaceRestriction.Step53
import Cayley.Comparison.Model.FaceRestriction.Step69
import Cayley.Comparison.Model.FaceRestriction.Step71
import Cayley.Comparison.Model.FaceRestriction.Step24
import Cayley.Comparison.Model.FaceRestriction.Step28
import Cayley.Comparison.Model.FaceRestriction.Step30
import Cayley.Comparison.Model.FaceRestriction.Step42
import Cayley.Comparison.Model.FaceRestriction.Step56
import Cayley.Comparison.Model.FaceRestriction.Step73
import Cayley.Comparison.Model.FaceRestriction.Step75
import Cayley.Comparison.Model.FaceRestriction.Step78
import Cayley.Comparison.Model.FaceRestriction.Recursion
import Cayley.Comparison.Model.FaceRestriction.Step25
import Cayley.Comparison.Model.FaceRestriction.Step29
import Cayley.Comparison.Model.FaceRestriction.Step45
import Cayley.Comparison.Model.FaceRestriction.Step47
import Cayley.Comparison.Model.FaceRestriction.Step48
import Cayley.Comparison.Model.FaceRestriction.Step52
import Cayley.Comparison.Model.FaceRestriction.Step70
import Cayley.Comparison.Model.FaceRestriction.Step84
import Cayley.Comparison.Model.FaceRestriction.Step13
import Cayley.Comparison.Model.FaceRestriction.Step26
import Cayley.Comparison.Model.FaceRestriction.Step50
import Cayley.Comparison.Model.FaceRestriction.Step62
import Cayley.Comparison.Model.FaceRestriction.Step63
import Cayley.Comparison.Model.FaceRestriction.Step72
import Cayley.Comparison.Model.FaceRestriction.Step79
import Cayley.Comparison.Model.FaceRestriction.Step80
import Cayley.Comparison.Model.FaceRestriction.Step83
import Cayley.Comparison.Model.FaceRestriction.Step86
import Cayley.Comparison.Model.FaceRestriction.Step14
import Cayley.Comparison.Model.FaceRestriction.Step32
import Cayley.Comparison.Model.FaceRestriction.Step64
import Cayley.Comparison.Model.FaceRestriction.Step76
import Cayley.Comparison.Model.FaceRestriction.Step33
import Cayley.Comparison.Model.FaceRestriction.Step57
import Cayley.Comparison.Model.FaceRestriction.Step81
import Cayley.Comparison.Model.FaceRestriction.Step09
import Cayley.Comparison.Model.FaceRestriction.Step35
import Cayley.Comparison.Model.FaceRestriction.Step82
import Cayley.Comparison.Model.FaceRestriction.Step15
import Cayley.Comparison.Model.FaceRestriction.Step49
import Cayley.Comparison.Model.FaceRestriction.Step66
import Cayley.Comparison.Model.FaceRestriction.Step54
import Cayley.Comparison.Model.FaceRestriction.Step55
import Cayley.Comparison.Model.FaceRestriction.Step58
import Cayley.Comparison.Model.FaceRestriction.Step65
import Cayley.Comparison.Model.FaceRestriction.OverModelData
import Cayley.Comparison.Model.FaceRestriction.Step59
import Cayley.Comparison.Model.FaceRestriction.Step60
import Cayley.Comparison.Model.FaceRestriction.Step67
import Cayley.Comparison.Model.FaceRestriction.Step61
import Cayley.Comparison.Model.FaceRestriction.Step68
import Cayley.Comparison.Model.FaceRestriction.Step85
import Cayley.Comparison.Model.FaceRestriction.Chains

-- Comparison/Model/FaceRestriction/Faces. The same at each of the four
-- closed faces: 012, 013, 023, and 123.
import Cayley.Comparison.Model.FaceRestriction.Faces.Table012
import Cayley.Comparison.Model.FaceRestriction.Faces.Table013
import Cayley.Comparison.Model.FaceRestriction.Faces.Table023
import Cayley.Comparison.Model.FaceRestriction.Faces.Maps012
import Cayley.Comparison.Model.FaceRestriction.Faces.Maps013
import Cayley.Comparison.Model.FaceRestriction.Faces.Maps023
import Cayley.Comparison.Model.FaceRestriction.Faces.Maps123
import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012
import Cayley.Comparison.Model.FaceRestriction.Faces.Kit013
import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023
import Cayley.Comparison.Model.FaceRestriction.Faces.Kit123
import Cayley.Comparison.Model.FaceRestriction.Faces.Main012
import Cayley.Comparison.Model.FaceRestriction.Faces.Main013
import Cayley.Comparison.Model.FaceRestriction.Faces.Main023
import Cayley.Comparison.Model.FaceRestriction.Faces.Main123

-- Comparison/Coherence. Hypothesis (C): the comparison commutes with
-- restriction to a face. `Main` leaves only the cube open.
import Cayley.Comparison.Coherence.FreeFaceInstance
import Cayley.Comparison.Coherence.Main

-- Comparison/Coherence/Relations. The induction step for (C), and table
-- cones, whose restriction to a face is strictly functorial.
import Cayley.Comparison.Coherence.Relations.Step01
import Cayley.Comparison.Coherence.Relations.Step02
import Cayley.Comparison.Coherence.Relations.Step03
import Cayley.Comparison.Coherence.Relations.Step05
import Cayley.Comparison.Coherence.Relations.Level
import Cayley.Comparison.Coherence.Relations.Step06
import Cayley.Comparison.Coherence.Relations.Step04
import Cayley.Comparison.Coherence.Relations.Hypotheses
import Cayley.Comparison.Coherence.Relations.Step07

-- Comparison/Coherence/Loops. The parametricity axiom makes the relevant
-- polymorphic loops trivial.
import Cayley.Comparison.Coherence.Loops.Step03
import Cayley.Comparison.Coherence.Loops.Step04
import Cayley.Comparison.Coherence.Loops.Step02
import Cayley.Comparison.Coherence.Loops.Step05

-- Comparison/Coherence/Lower. The relation of the next level splits into the
-- one below and the new part, given that it keeps labels.
import Cayley.Comparison.Coherence.Lower.Step04
import Cayley.Comparison.Coherence.Lower.Step05
import Cayley.Comparison.Coherence.Lower.Step02
import Cayley.Comparison.Coherence.Lower.Step06
import Cayley.Comparison.Coherence.Lower.Step07
import Cayley.Comparison.Coherence.Lower.Step08
import Cayley.Comparison.Coherence.Lower.Step03
import Cayley.Comparison.Coherence.Lower.Step09

-- Comparison/Coherence/Keep. The relation of (C) keeps the labels of a cone.
import Cayley.Comparison.Coherence.Keep.Step01
import Cayley.Comparison.Coherence.Keep.Step02
import Cayley.Comparison.Coherence.Keep.Step03
import Cayley.Comparison.Coherence.Keep.Step04

-- Comparison/Coherence/Transfer. Carrying (C) from one level to the next.
import Cayley.Comparison.Coherence.Transfer.Step04
import Cayley.Comparison.Coherence.Transfer.Step06
import Cayley.Comparison.Coherence.Transfer.Step05
import Cayley.Comparison.Coherence.Transfer.Step02
import Cayley.Comparison.Coherence.Transfer.Step03
import Cayley.Comparison.Coherence.Transfer.Step07
import Cayley.Comparison.Coherence.Transfer.Step01
import Cayley.Comparison.Coherence.Transfer.Step08

-- Comparison/Coherence/NextLevel. The step at every level, and the lowest
-- level.
import Cayley.Comparison.Coherence.NextLevel.Step02
import Cayley.Comparison.Coherence.NextLevel.Step03
import Cayley.Comparison.Coherence.NextLevel.Step04
import Cayley.Comparison.Coherence.NextLevel.Step06
import Cayley.Comparison.Coherence.NextLevel.Step01
import Cayley.Comparison.Coherence.NextLevel.Step05
import Cayley.Comparison.Coherence.NextLevel.Step07
import Cayley.Comparison.Coherence.NextLevel.Step09
import Cayley.Comparison.Coherence.NextLevel.Step08
import Cayley.Comparison.Coherence.NextLevel.Step10
import Cayley.Comparison.Coherence.NextLevel.Step11

-- Comparison/Cube. The last hypothesis, the cube. `Main` reduces the
-- comparison to one step, which `Chain3` supplies.
import Cayley.Comparison.Cube.Main

-- Comparison/Cube/Setup. The six graphs of the cube, the maps between them,
-- and the three chains they form.
import Cayley.Comparison.Cube.Setup.TriangleEdges
import Cayley.Comparison.Cube.Setup.PackageHomotopy
import Cayley.Comparison.Cube.Setup.GraphPackages
import Cayley.Comparison.Cube.Setup.TriangleHomotopy
import Cayley.Comparison.Cube.Setup.ChainsGeneric
import Cayley.Comparison.Cube.Setup.FaceEvaluation
import Cayley.Comparison.Cube.Setup.Vertices
import Cayley.Comparison.Cube.Setup.Chains
import Cayley.Comparison.Cube.Setup.Triangles

-- Comparison/Cube/Agreement. The agreement of two naturality relations at
-- one cell.
import Cayley.Comparison.Cube.Agreement.Division
import Cayley.Comparison.Cube.Agreement.WordTriangles
import Cayley.Comparison.Cube.Agreement.Agreement
import Cayley.Comparison.Cube.Agreement.AgreementDivided
import Cayley.Comparison.Cube.Agreement.DivisionInstance
import Cayley.Comparison.Cube.Agreement.Main

-- Comparison/Cube/ChainModels. The simplicial model at the three chains.
import Cayley.Comparison.Cube.ChainModels.ExtensionInterface
import Cayley.Comparison.Cube.ChainModels.ClosureCube
import Cayley.Comparison.Cube.ChainModels.Models
import Cayley.Comparison.Cube.ChainModels.TransferAtChains
import Cayley.Comparison.Cube.ChainModels.CompositionAtChain
import Cayley.Comparison.Cube.ChainModels.Transfers
import Cayley.Comparison.Cube.ChainModels.Interpretations
import Cayley.Comparison.Cube.ChainModels.CompositionAtCube

-- Comparison/Cube/GivenTriangles. The triangles that naturality supplies, in
-- the form the chains expect.
import Cayley.Comparison.Cube.GivenTriangles.Step01
import Cayley.Comparison.Cube.GivenTriangles.Step05
import Cayley.Comparison.Cube.GivenTriangles.Step07
import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints
import Cayley.Comparison.Cube.GivenTriangles.CanonicalPointsReductions
import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces
import Cayley.Comparison.Cube.GivenTriangles.Step02
import Cayley.Comparison.Cube.GivenTriangles.Step03
import Cayley.Comparison.Cube.GivenTriangles.Step04
import Cayley.Comparison.Cube.GivenTriangles.Step06
import Cayley.Comparison.Cube.GivenTriangles.Step09
import Cayley.Comparison.Cube.GivenTriangles.Step08

-- Comparison/Cube/Tower. The top part of the cube, level by level.
import Cayley.Comparison.Cube.Tower.Junction
import Cayley.Comparison.Cube.Tower.Step23
import Cayley.Comparison.Cube.Tower.Step03
import Cayley.Comparison.Cube.Tower.Step01
import Cayley.Comparison.Cube.Tower.Step02
import Cayley.Comparison.Cube.Tower.Step04
import Cayley.Comparison.Cube.Tower.Step07
import Cayley.Comparison.Cube.Tower.Step15
import Cayley.Comparison.Cube.Tower.Step05
import Cayley.Comparison.Cube.Tower.Step16
import Cayley.Comparison.Cube.Tower.Step22
import Cayley.Comparison.Cube.Tower.Step06
import Cayley.Comparison.Cube.Tower.Step17
import Cayley.Comparison.Cube.Tower.Step18
import Cayley.Comparison.Cube.Tower.Step24
import Cayley.Comparison.Cube.Tower.Step08
import Cayley.Comparison.Cube.Tower.Step09
import Cayley.Comparison.Cube.Tower.Step19
import Cayley.Comparison.Cube.Tower.State
import Cayley.Comparison.Cube.Tower.Step10
import Cayley.Comparison.Cube.Tower.StateAllFaces
import Cayley.Comparison.Cube.Tower.Step11
import Cayley.Comparison.Cube.Tower.Step12
import Cayley.Comparison.Cube.Tower.Step20
import Cayley.Comparison.Cube.Tower.Step13
import Cayley.Comparison.Cube.Tower.Step21
import Cayley.Comparison.Cube.Tower.Step14
import Cayley.Comparison.Cube.Tower.Step25

-- Comparison/Cube/TowerState. What the induction carries from one level to
-- the next, at the cube's own graphs.
import Cayley.Comparison.Cube.TowerState.Step18
import Cayley.Comparison.Cube.TowerState.Step13
import Cayley.Comparison.Cube.TowerState.Step19
import Cayley.Comparison.Cube.TowerState.Step06
import Cayley.Comparison.Cube.TowerState.Step08
import Cayley.Comparison.Cube.TowerState.Step17
import Cayley.Comparison.Cube.TowerState.State
import Cayley.Comparison.Cube.TowerState.Step02
import Cayley.Comparison.Cube.TowerState.Step10
import Cayley.Comparison.Cube.TowerState.StateStep
import Cayley.Comparison.Cube.TowerState.Step07
import Cayley.Comparison.Cube.TowerState.Step09
import Cayley.Comparison.Cube.TowerState.Step12
import Cayley.Comparison.Cube.TowerState.EdgeSteps
import Cayley.Comparison.Cube.TowerState.Step11
import Cayley.Comparison.Cube.TowerState.Step14
import Cayley.Comparison.Cube.TowerState.Step15
import Cayley.Comparison.Cube.TowerState.Step16
import Cayley.Comparison.Cube.TowerState.ContextState
import Cayley.Comparison.Cube.TowerState.ParameterTypes

-- Comparison/Cube/SharedFace. The two tetrahedra agree on the face they
-- share.
import Cayley.Comparison.Cube.SharedFace.Step02
import Cayley.Comparison.Cube.SharedFace.Step03
import Cayley.Comparison.Cube.SharedFace.Step04
import Cayley.Comparison.Cube.SharedFace.Main

-- Comparison/Cube/GivenWedges. The two given apex faces of chain 1, and
-- their level steps.
import Cayley.Comparison.Cube.GivenWedges.Step04
import Cayley.Comparison.Cube.GivenWedges.Step05
import Cayley.Comparison.Cube.GivenWedges.Step06
import Cayley.Comparison.Cube.GivenWedges.Step10
import Cayley.Comparison.Cube.GivenWedges.Step07
import Cayley.Comparison.Cube.GivenWedges.Step11
import Cayley.Comparison.Cube.GivenWedges.Step08
import Cayley.Comparison.Cube.GivenWedges.Step12
import Cayley.Comparison.Cube.GivenWedges.Step09
import Cayley.Comparison.Cube.GivenWedges.Step13
import Cayley.Comparison.Cube.GivenWedges.Step14
import Cayley.Comparison.Cube.GivenWedges.Step15
import Cayley.Comparison.Cube.GivenWedges.Step16

-- Comparison/Cube/Readings. Passing between points of the simplicial model
-- and naturality data, in both directions.
import Cayley.Comparison.Cube.Readings.Step19
import Cayley.Comparison.Cube.Readings.Step01
import Cayley.Comparison.Cube.Readings.Step02
import Cayley.Comparison.Cube.Readings.Step09
import Cayley.Comparison.Cube.Readings.Step16
import Cayley.Comparison.Cube.Readings.Step04
import Cayley.Comparison.Cube.Readings.Step03
import Cayley.Comparison.Cube.Readings.Step05
import Cayley.Comparison.Cube.Readings.Step10
import Cayley.Comparison.Cube.Readings.Step11
import Cayley.Comparison.Cube.Readings.Step17
import Cayley.Comparison.Cube.Readings.Step13
import Cayley.Comparison.Cube.Readings.Step18
import Cayley.Comparison.Cube.Readings.Step08
import Cayley.Comparison.Cube.Readings.Step06
import Cayley.Comparison.Cube.Readings.Step07
import Cayley.Comparison.Cube.Readings.Step12
import Cayley.Comparison.Cube.Readings.Step14
import Cayley.Comparison.Cube.Readings.Step15

-- Comparison/Cube/ContextWedges. The given faces of chains 1 and 2 over a
-- context and how their edges agree, with the general lemmas that chain 3
-- also uses.
import Cayley.Comparison.Cube.ContextWedges.Step18
import Cayley.Comparison.Cube.ContextWedges.Step01
import Cayley.Comparison.Cube.ContextWedges.Step12
import Cayley.Comparison.Cube.ContextWedges.Step23
import Cayley.Comparison.Cube.ContextWedges.Step13
import Cayley.Comparison.Cube.ContextWedges.Step19
import Cayley.Comparison.Cube.ContextWedges.Step30
import Cayley.Comparison.Cube.ContextWedges.Step31
import Cayley.Comparison.Cube.ContextWedges.Step33
import Cayley.Comparison.Cube.ContextWedges.Step34
import Cayley.Comparison.Cube.ContextWedges.Step02
import Cayley.Comparison.Cube.ContextWedges.Step32
import Cayley.Comparison.Cube.ContextWedges.Step09
import Cayley.Comparison.Cube.ContextWedges.Step03
import Cayley.Comparison.Cube.ContextWedges.Step05
import Cayley.Comparison.Cube.ContextWedges.Step15
import Cayley.Comparison.Cube.ContextWedges.Step04
import Cayley.Comparison.Cube.ContextWedges.Step20
import Cayley.Comparison.Cube.ContextWedges.Step06
import Cayley.Comparison.Cube.ContextWedges.Step07
import Cayley.Comparison.Cube.ContextWedges.Step08
import Cayley.Comparison.Cube.ContextWedges.Step14
import Cayley.Comparison.Cube.ContextWedges.Step16
import Cayley.Comparison.Cube.ContextWedges.Step25
import Cayley.Comparison.Cube.ContextWedges.Step10
import Cayley.Comparison.Cube.ContextWedges.Step26
import Cayley.Comparison.Cube.ContextWedges.Step27
import Cayley.Comparison.Cube.ContextWedges.Step11
import Cayley.Comparison.Cube.ContextWedges.Step28
import Cayley.Comparison.Cube.ContextWedges.Step29
import Cayley.Comparison.Cube.ContextWedges.Step35
import Cayley.Comparison.Cube.ContextWedges.Step24
import Cayley.Comparison.Cube.ContextWedges.Step36
import Cayley.Comparison.Cube.ContextWedges.Step21
import Cayley.Comparison.Cube.ContextWedges.Step22

-- Comparison/Cube/CoherenceState. The coherence condition on states, and its
-- step.
import Cayley.Comparison.Cube.CoherenceState.Step02
import Cayley.Comparison.Cube.CoherenceState.Step03
import Cayley.Comparison.Cube.CoherenceState.Step10
import Cayley.Comparison.Cube.CoherenceState.Step15
import Cayley.Comparison.Cube.CoherenceState.Step04
import Cayley.Comparison.Cube.CoherenceState.Step11
import Cayley.Comparison.Cube.CoherenceState.Step12
import Cayley.Comparison.Cube.CoherenceState.Step08
import Cayley.Comparison.Cube.CoherenceState.Step09
import Cayley.Comparison.Cube.CoherenceState.Step13
import Cayley.Comparison.Cube.CoherenceState.Step14
import Cayley.Comparison.Cube.CoherenceState.Predicate1
import Cayley.Comparison.Cube.CoherenceState.Predicate2
import Cayley.Comparison.Cube.CoherenceState.Step05
import Cayley.Comparison.Cube.CoherenceState.Step06
import Cayley.Comparison.Cube.CoherenceState.Step16
import Cayley.Comparison.Cube.CoherenceState.Step17
import Cayley.Comparison.Cube.CoherenceState.State
import Cayley.Comparison.Cube.CoherenceState.Step07
import Cayley.Comparison.Cube.CoherenceState.Step18
import Cayley.Comparison.Cube.CoherenceState.Step19
import Cayley.Comparison.Cube.CoherenceState.Step20
import Cayley.Comparison.Cube.CoherenceState.Main

-- Comparison/Cube/LastLevel. The last level of the cube. `Main` gives the
-- comparison over six remaining inputs.
import Cayley.Comparison.Cube.LastLevel.Step08
import Cayley.Comparison.Cube.LastLevel.Step12
import Cayley.Comparison.Cube.LastLevel.Step15
import Cayley.Comparison.Cube.LastLevel.Step16
import Cayley.Comparison.Cube.LastLevel.Step01
import Cayley.Comparison.Cube.LastLevel.Step02
import Cayley.Comparison.Cube.LastLevel.Step03
import Cayley.Comparison.Cube.LastLevel.Step04
import Cayley.Comparison.Cube.LastLevel.Step18
import Cayley.Comparison.Cube.LastLevel.Step19
import Cayley.Comparison.Cube.LastLevel.Step05
import Cayley.Comparison.Cube.LastLevel.Step06
import Cayley.Comparison.Cube.LastLevel.Step07
import Cayley.Comparison.Cube.LastLevel.Step09
import Cayley.Comparison.Cube.LastLevel.Step13
import Cayley.Comparison.Cube.LastLevel.Step20
import Cayley.Comparison.Cube.LastLevel.Step22
import Cayley.Comparison.Cube.LastLevel.Step10
import Cayley.Comparison.Cube.LastLevel.Step14
import Cayley.Comparison.Cube.LastLevel.Step21
import Cayley.Comparison.Cube.LastLevel.Step23
import Cayley.Comparison.Cube.LastLevel.Step11
import Cayley.Comparison.Cube.LastLevel.Step24
import Cayley.Comparison.Cube.LastLevel.Step25
import Cayley.Comparison.Cube.LastLevel.TopParts
import Cayley.Comparison.Cube.LastLevel.Main

-- Comparison/Cube/Links. From the given faces to the coherence condition.
import Cayley.Comparison.Cube.Links.Step08
import Cayley.Comparison.Cube.Links.Step05
import Cayley.Comparison.Cube.Links.Step01
import Cayley.Comparison.Cube.Links.Step03
import Cayley.Comparison.Cube.Links.Step02
import Cayley.Comparison.Cube.Links.Step06
import Cayley.Comparison.Cube.Links.Step04
import Cayley.Comparison.Cube.Links.Step07

-- Comparison/Cube/Horns. Horns extended by one edge, and how they are read;
-- shared by the chains.
import Cayley.Comparison.Cube.Horns.Step20
import Cayley.Comparison.Cube.Horns.Step23
import Cayley.Comparison.Cube.Horns.Step11
import Cayley.Comparison.Cube.Horns.Step18
import Cayley.Comparison.Cube.Horns.Step15
import Cayley.Comparison.Cube.Horns.Step21
import Cayley.Comparison.Cube.Horns.Step22
import Cayley.Comparison.Cube.Horns.Step02
import Cayley.Comparison.Cube.Horns.Step28
import Cayley.Comparison.Cube.Horns.Step01
import Cayley.Comparison.Cube.Horns.Step12
import Cayley.Comparison.Cube.Horns.Step24
import Cayley.Comparison.Cube.Horns.Step06
import Cayley.Comparison.Cube.Horns.Step03
import Cayley.Comparison.Cube.Horns.Step04
import Cayley.Comparison.Cube.Horns.Step07
import Cayley.Comparison.Cube.Horns.Step09
import Cayley.Comparison.Cube.Horns.Step13
import Cayley.Comparison.Cube.Horns.Step05
import Cayley.Comparison.Cube.Horns.Step08
import Cayley.Comparison.Cube.Horns.Step10
import Cayley.Comparison.Cube.Horns.Step25
import Cayley.Comparison.Cube.Horns.Step27
import Cayley.Comparison.Cube.Horns.Step16
import Cayley.Comparison.Cube.Horns.Step26
import Cayley.Comparison.Cube.Horns.Step17
import Cayley.Comparison.Cube.Horns.Step30
import Cayley.Comparison.Cube.Horns.Step29

-- Comparison/Cube/Chain1. Chain 1's three inputs.
import Cayley.Comparison.Cube.Chain1.Step05
import Cayley.Comparison.Cube.Chain1.Step22
import Cayley.Comparison.Cube.Chain1.Step10
import Cayley.Comparison.Cube.Chain1.Wedge
import Cayley.Comparison.Cube.Chain1.Step01
import Cayley.Comparison.Cube.Chain1.Step02
import Cayley.Comparison.Cube.Chain1.Step03
import Cayley.Comparison.Cube.Chain1.Step06
import Cayley.Comparison.Cube.Chain1.Step09
import Cayley.Comparison.Cube.Chain1.Step12
import Cayley.Comparison.Cube.Chain1.Step13
import Cayley.Comparison.Cube.Chain1.Step18
import Cayley.Comparison.Cube.Chain1.Step11
import Cayley.Comparison.Cube.Chain1.Step14
import Cayley.Comparison.Cube.Chain1.Step19
import Cayley.Comparison.Cube.Chain1.Step25
import Cayley.Comparison.Cube.Chain1.Step26
import Cayley.Comparison.Cube.Chain1.Step07
import Cayley.Comparison.Cube.Chain1.Step16
import Cayley.Comparison.Cube.Chain1.Step08
import Cayley.Comparison.Cube.Chain1.LowerAgreement
import Cayley.Comparison.Cube.Chain1.Step20
import Cayley.Comparison.Cube.Chain1.Step23
import Cayley.Comparison.Cube.Chain1.Step21
import Cayley.Comparison.Cube.Chain1.Step24
import Cayley.Comparison.Cube.Chain1.Step04
import Cayley.Comparison.Cube.Chain1.Step15
import Cayley.Comparison.Cube.Chain1.Step17
import Cayley.Comparison.Cube.Chain1.LevelStep
import Cayley.Comparison.Cube.Chain1.Main

-- Comparison/Cube/Chain2. Chain 2's three inputs, for any choice of the face
-- (L, U, T′).
import Cayley.Comparison.Cube.Chain2.Step09
import Cayley.Comparison.Cube.Chain2.Step01
import Cayley.Comparison.Cube.Chain2.Step10
import Cayley.Comparison.Cube.Chain2.Step14
import Cayley.Comparison.Cube.Chain2.Wedge
import Cayley.Comparison.Cube.Chain2.Step11
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter
import Cayley.Comparison.Cube.Chain2.Step03
import Cayley.Comparison.Cube.Chain2.Step13
import Cayley.Comparison.Cube.Chain2.Step04
import Cayley.Comparison.Cube.Chain2.Step15
import Cayley.Comparison.Cube.Chain2.Step17
import Cayley.Comparison.Cube.Chain2.Step02
import Cayley.Comparison.Cube.Chain2.Step06
import Cayley.Comparison.Cube.Chain2.Step12
import Cayley.Comparison.Cube.Chain2.Step16
import Cayley.Comparison.Cube.Chain2.Step18
import Cayley.Comparison.Cube.Chain2.Step20
import Cayley.Comparison.Cube.Chain2.Step21
import Cayley.Comparison.Cube.Chain2.Step22
import Cayley.Comparison.Cube.Chain2.Step19
import Cayley.Comparison.Cube.Chain2.Step23
import Cayley.Comparison.Cube.Chain2.Step24
import Cayley.Comparison.Cube.Chain2.Step25
import Cayley.Comparison.Cube.Chain2.Step27
import Cayley.Comparison.Cube.Chain2.Step05
import Cayley.Comparison.Cube.Chain2.Step26
import Cayley.Comparison.Cube.Chain2.Step28
import Cayley.Comparison.Cube.Chain2.Step07
import Cayley.Comparison.Cube.Chain2.Step29
import Cayley.Comparison.Cube.Chain2.Step08
import Cayley.Comparison.Cube.Chain2.Step30
import Cayley.Comparison.Cube.Chain2.LevelStep
import Cayley.Comparison.Cube.Chain2.Main

-- Comparison/Cube/Chain3. Chain 3, which supplies the face (L, U, T′) that
-- chain 2 needs, and the step of that face.
import Cayley.Comparison.Cube.Chain3.Step43
import Cayley.Comparison.Cube.Chain3.Step48
import Cayley.Comparison.Cube.Chain3.Step11
import Cayley.Comparison.Cube.Chain3.Step12
import Cayley.Comparison.Cube.Chain3.Step13
import Cayley.Comparison.Cube.Chain3.Step35
import Cayley.Comparison.Cube.Chain3.Step36
import Cayley.Comparison.Cube.Chain3.Step51
import Cayley.Comparison.Cube.Chain3.Step02
import Cayley.Comparison.Cube.Chain3.Step27
import Cayley.Comparison.Cube.Chain3.Step30
import Cayley.Comparison.Cube.Chain3.Step33
import Cayley.Comparison.Cube.Chain3.Step61
import Cayley.Comparison.Cube.Chain3.Step09
import Cayley.Comparison.Cube.Chain3.Step14
import Cayley.Comparison.Cube.Chain3.Step15
import Cayley.Comparison.Cube.Chain3.Step31
import Cayley.Comparison.Cube.Chain3.Step46
import Cayley.Comparison.Cube.Chain3.Step63
import Cayley.Comparison.Cube.Chain3.Step32
import Cayley.Comparison.Cube.Chain3.Step64
import Cayley.Comparison.Cube.Chain3.Step01
import Cayley.Comparison.Cube.Chain3.Step34
import Cayley.Comparison.Cube.Chain3.Step37
import Cayley.Comparison.Cube.Chain3.Step39
import Cayley.Comparison.Cube.Chain3.Step40
import Cayley.Comparison.Cube.Chain3.Step03
import Cayley.Comparison.Cube.Chain3.Step38
import Cayley.Comparison.Cube.Chain3.Step53
import Cayley.Comparison.Cube.Chain3.Step04
import Cayley.Comparison.Cube.Chain3.Step05
import Cayley.Comparison.Cube.Chain3.Step16
import Cayley.Comparison.Cube.Chain3.Step06
import Cayley.Comparison.Cube.Chain3.Step07
import Cayley.Comparison.Cube.Chain3.Step17
import Cayley.Comparison.Cube.Chain3.Step22
import Cayley.Comparison.Cube.Chain3.Step25
import Cayley.Comparison.Cube.Chain3.Step26
import Cayley.Comparison.Cube.Chain3.Step08
import Cayley.Comparison.Cube.Chain3.Step18
import Cayley.Comparison.Cube.Chain3.Step23
import Cayley.Comparison.Cube.Chain3.Step28
import Cayley.Comparison.Cube.Chain3.Step44
import Cayley.Comparison.Cube.Chain3.Step47
import Cayley.Comparison.Cube.Chain3.Step19
import Cayley.Comparison.Cube.Chain3.Step20
import Cayley.Comparison.Cube.Chain3.Step24
import Cayley.Comparison.Cube.Chain3.Step29
import Cayley.Comparison.Cube.Chain3.Step65
import Cayley.Comparison.Cube.Chain3.WedgeTower
import Cayley.Comparison.Cube.Chain3.Step21
import Cayley.Comparison.Cube.Chain3.Step41
import Cayley.Comparison.Cube.Chain3.Step62
import Cayley.Comparison.Cube.Chain3.Step66
import Cayley.Comparison.Cube.Chain3.Step42
import Cayley.Comparison.Cube.Chain3.Step52
import Cayley.Comparison.Cube.Chain3.Step67
import Cayley.Comparison.Cube.Chain3.Step45
import Cayley.Comparison.Cube.Chain3.Step54
import Cayley.Comparison.Cube.Chain3.Step56
import Cayley.Comparison.Cube.Chain3.Step68
import Cayley.Comparison.Cube.Chain3.GivenTriangles
import Cayley.Comparison.Cube.Chain3.Step55
import Cayley.Comparison.Cube.Chain3.Step57
import Cayley.Comparison.Cube.Chain3.Step69
import Cayley.Comparison.Cube.Chain3.Step70
import Cayley.Comparison.Cube.Chain3.Step49
import Cayley.Comparison.Cube.Chain3.Step58
import Cayley.Comparison.Cube.Chain3.Step72
import Cayley.Comparison.Cube.Chain3.ThirdFace
import Cayley.Comparison.Cube.Chain3.Step50
import Cayley.Comparison.Cube.Chain3.Step59
import Cayley.Comparison.Cube.Chain3.Step60
import Cayley.Comparison.Cube.Chain3.Step71
import Cayley.Comparison.Cube.Chain3.Step73
import Cayley.Comparison.Cube.Chain3.Step74
import Cayley.Comparison.Cube.Chain3.Main

-- Comparison/Cube/Assembly. The six inputs, discharged in turn.
import Cayley.Comparison.Cube.Assembly.OverChain2
import Cayley.Comparison.Cube.Assembly.OverChain3

-- What is proved: every theorem of the paper that is formalised.
import Cayley.Theorems
