# Comparison/Model/FaceRestriction

Restricting the model to a face of a tetrahedron gives the model of that face.

Restricting the simplicial model along a face of the simplex gives the
simplicial model of that face.  The restriction of a type is not equal to the
type over the face, so the statement is an isomorphism of contexts, compatible
with types, substitutions, and terms up to the model's own conversions.
`Restriction` defines the restriction and fixes the notation, and `Recursion`
states the theorem as a recursion over the language with one clause for each
former.  Steps 01 to 44 show that restriction commutes with substitution, the
types of objects and arrows, Π, and identity types; Steps 45 to 82 prove the
clauses, with composition (54 to 62) and J (69 to 82) as the longest; and
`OverModelData` puts them together.  `Chains` specialises the result to a triangle in a chain of
three maps.
`Step86` adds that further restriction, to an edge of the face, is compatible
with all this.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Restriction`](Restriction.agda) | Restriction of contexts, types, and maps of the simplicial model along a face of the simplex. |
| [`Recursion`](Recursion.agda) | Restricting the interpretation of the language to a face gives the interpretation over that face, if each former of the language has a clause that says so. |
| [`OverModelData`](OverModelData.agda) | Restricting the interpretation of the language to a face gives the interpretation over that face, given this for the object type, the arrow type, and composition. |
| [`Chains`](Chains.agda) | At a triangle in a chain of three maps, the points of a context are its points in the triangle's own model, given this for objects, arrows, and composition. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The labels of the arrow type at vertices, edges, and triangles (graph, naturality relation, ternary relation) respect outer equality in all their data. |
| [`Step02`](Step02.agda) | The composition of arrows at vertices, edges, and triangles respects outer equality in all its data. |
| [`Step03`](Step03.agda) | Restricting a boundary along a face of the simplex commutes with restricting it to smaller faces, for boundaries with edges and triangles. |
| [`Step04`](Step04.agda) | Restriction to a face commutes with products of contexts, with the empty context, and with the maps into them. |
| [`Step05`](Step05.agda) | A relation, level by level, between boundaries over faces of two different simplices, and the identity types along it. |
| [`Step06`](Step06.agda) | Restriction of terms to a face; the boundary of a restricted term is the restriction of the term's boundary. |
| [`Step07`](Step07.agda) | An object type restricted to a face is the object type of any data that agree with the restricted data, face by face. |
| [`Step08`](Step08.agda) | The labels of two arrow types agree at related points if their data do, at vertices, edges, and triangles. |
| [`Step09`](Step09.agda) | The compositions of two arrow types agree at related arguments if their data do, at vertices, edges, and triangles. |
| [`Step10`](Step10.agda) | An arrow type restricted to a face is the arrow type of any data that agree with the restricted data, face by face. |
| [`Step11`](Step11.agda) | The comparison map ι▷ for context extension: from the extension of a restricted context by a restricted type to the restriction of the extended context. |
| [`Step12`](Step12.agda) | The comparison map from pairs of objects over a face to restricted pairs of objects, and its action on points. |
| [`Step13`](Step13.agda) | The object type of a chain of three maps, restricted to the triangle {1,2,3}, is the object type of that triangle's own model. |
| [`Step14`](Step14.agda) | The arrow type of a chain of three maps, restricted to the triangle {1,2,3}, is the arrow type of that triangle's own model. |
| [`Step15`](Step15.agda) | Over a chain of three maps, the composition of arrows at the faces of the triangle {1,2,3} is that of the triangle's own model. |
| [`Step16`](Step16.agda) | The level-by-level relation between two boundaries is unchanged when the point that one of them is read from moves along an outer path. |
| [`Step17`](Step17.agda) | The map that restriction induces on boundaries has an inverse, natural in the face. |
| [`Step18`](Step18.agda) | The map from the restriction of an extended context back to the extension of the restricted context. |
| [`Step19`](Step19.agda) | The comparison map for context extension and its inverse compose to the identities, and are compatible with weakening. |
| [`Step20`](Step20.agda) | Restriction of a type to a face commutes with substitution into the type, at vertices and edges. |
| [`Step21`](Step21.agda) | Restriction of a type to a face commutes with substitution into the type, triangles included. |
| [`Step22`](Step22.agda) | Restriction of a term to a face commutes with substitution into the term. |
| [`Step23`](Step23.agda) | Restriction of a term to a face commutes with coercion along a conversion of types. |
| [`Step24`](Step24.agda) | The lifting of an isomorphism of contexts to extended contexts is an isomorphism. |
| [`Step25`](Step25.agda) | Restriction to a face commutes with the context of one object: the comparison map and its inverse. |
| [`Step26`](Step26.agda) | Restriction to a face commutes with reading an object as a term of the type of objects. |
| [`Step27`](Step27.agda) | Restriction of boundaries to a face commutes with substitution, for boundaries that include triangles. |
| [`Step28`](Step28.agda) | Restriction to a face commutes with the lifting of a substitution along a type. |
| [`Step29`](Step29.agda) | Restriction to a face commutes with the extension of a substitution by a term. |
| [`Step30`](Step30.agda) | The context map of a conversion, composed with an extension by a term and with the context map of a converse conversion. |
| [`Step31`](Step31.agda) | The comparison map for the extension of a restricted context by an object. |
| [`Step32`](Step32.agda) | Restriction to a face commutes with the extension of a substitution by an object, for any object over the face that matches the restricted one. |
| [`Step33`](Step33.agda) | For any object type over the face, the comparison of the contexts of one object has a right inverse, so that Step32 applies to the restricted object itself. |
| [`Step34`](Step34.agda) | A map into the context of one object is determined by its object labels. |
| [`Step35`](Step35.agda) | Restriction to a face commutes with the lifting of a substitution along an object. |
| [`Step36`](Step36.agda) | Restriction to a face commutes with identities and composites of maps, and respects equality of maps. |
| [`Step37`](Step37.agda) | The curried products over boundaries that make up Π are unchanged by restriction to a face, and so is their application. |
| [`Step38`](Step38.agda) | Three tools for terms along a face: reflexivity at a coerced point, application of functions at triangles, and restriction of equal terms. |
| [`Step39`](Step39.agda) | Restriction to a face commutes with Π, at vertices and edges. |
| [`Step40`](Step40.agda) | Restriction to a face commutes with Π, triangles included. |
| [`Step41`](Step41.agda) | Restriction to a face commutes with the inverse of λ-abstraction. |
| [`Step42`](Step42.agda) | Restriction to a face commutes with variables and with reflexivity. |
| [`Step43`](Step43.agda) | Restriction to a face commutes with the type of paths from a given term. |
| [`Step44`](Step44.agda) | Restriction to a face commutes with identity types, and with the map that a term gives into the extended context. |
| [`Step45`](Step45.agda) | From comparisons over a face for a context and for a type over it, the comparison for the extended context, with its inverse. |
| [`Step46`](Step46.agda) | For Π, identity types, and substitution into types, the type over the face is the restricted type, if this holds for the types it is built from. |
| [`Step47`](Step47.agda) | For identities, composites, weakenings, the map to the empty context, and weakened objects, the datum over the face is the restricted one, if its parts are. |
| [`Step48`](Step48.agda) | How liftings of a substitution compose with each other, with extensions, and with the context maps of conversions. |
| [`Step49`](Step49.agda) | For extension of a substitution by an object, and lifting along an object, the map over the face is the restricted map, if its parts are. |
| [`Step50`](Step50.agda) | For extension of a substitution by a term, lifting along a type, and the reflexivity map, the map over the face is the restricted map, if its parts are. |
| [`Step51`](Step51.agda) | Relations between terms of two convertible types compose, invert, and are stable under substitution, whatever the conversions. |
| [`Step52`](Step52.agda) | For variables, reflexivity, and substitution into terms, the term over the face is the restricted term, if its parts are. |
| [`Step53`](Step53.agda) | For a coercion along a conversion, the term over the face is the restricted term, if the coerced term is. |
| [`Step54`](Step54.agda) | A composite of two terms over the face is the restricted composite, if the terms are restrictions and the composition over the face is the restricted composition. |
| [`Step55`](Step55.agda) | The clause of Step54 for an interpretation with four levels read at three, if its composition reads as one with three levels. |
| [`Step56`](Step56.agda) | How the comparison for an extended context acts on the new component of a point, at each of the three levels. |
| [`Step57`](Step57.agda) | The composition of a generic pair, at each level, is the composition of the pair's own components; the same components are compared across a face. |
| [`Step58`](Step58.agda) | What a chain must supply for its composition to restrict to a face: that the compositions at vertices, edges, and triangles do. |
| [`Step59`](Step59.agda) | At a triangle, the composite of a generic pair over the face is the restricted composite, if the composition of triangles restricts. |
| [`Step60`](Step60.agda) | At edges and vertices, the composite of a generic pair over the face is the restricted composite, if the compositions of edges and vertices restrict. |
| [`Step61`](Step61.agda) | The composition over a face is the restricted composition, if the compositions at vertices, edges, and triangles restrict. |
| [`Step62`](Step62.agda) | A composition with four levels, read at three, is the composition of its lower three levels. |
| [`Step63`](Step63.agda) | For the type of arrows between two objects, the type over the face is the restricted type, if the objects and the arrow type are. |
| [`Step64`](Step64.agda) | The three conversions of types of arrows that the hypothesis on composition mentions, over any comparison of the contexts of three objects. |
| [`Step65`](Step65.agda) | The comparison maps for the contexts of one, two, and three objects are the steps of the recursion, whatever the compositions. |
| [`Step66`](Step66.agda) | For the last object variable of a context, the object over the face is the restricted one. |
| [`Step67`](Step67.agda) | In a context extended by an object, the new object variable over the face is the restricted one, and so is a weakened object if the object was. |
| [`Step68`](Step68.agda) | The conversions of types of arrows that the hypothesis on composition mentions, at the comparison maps that Step54 names. |
| [`Step69`](Step69.agda) | What relates the data of a J-term over a face to the restricted data, and the comparison of the two J-terms at vertices. |
| [`Step70`](Step70.agda) | For a J-term at a triangle, its vertex and edge data over the face are related to the restricted ones. |
| [`Step71`](Step71.agda) | Two J-terms over two simplices have the same label at a triangle, if all their data there are related. |
| [`Step72`](Step72.agda) | At a triangle, the label of a J-term over the face is the label of the original J-term. |
| [`Step73`](Step73.agda) | At an edge, the label of a J-term over the face is the label of the original J-term. |
| [`Step74`](Step74.agda) | The labels of a type over a twice extended context respect outer equality of the two new components of a point. |
| [`Step75`](Step75.agda) | A motive over the face that converts to the restricted motive has related labels, as the comparison of J-terms needs. |
| [`Step76`](Step76.agda) | J over the restricted data is the restricted J-term, if its motive converts to the restricted motive and the bases have related labels. |
| [`Step77`](Step77.agda) | The context map of a conversion depends only on its two types, and the inverse of λ commutes with the congruence of Π. |
| [`Step78`](Step78.agda) | For the type of paths from a given term, the type over the face is the restricted type, if the underlying type and the term are. |
| [`Step79`](Step79.agda) | For λ-abstraction and its inverse, the term over the face is the restricted term, if its parts are. |
| [`Step80`](Step80.agda) | The maps between twice extended contexts, and the conversions, that compare two J-terms along a comparison of their contexts. |
| [`Step81`](Step81.agda) | The bases of the restricted and of the original J-term have related labels at every level, as Step76 asks. |
| [`Step82`](Step82.agda) | For J, the term over the face is the restricted term, if its type, its point, its motive, and its base are. |
| [`Step83`](Step83.agda) | Localisation to a face, with the clauses for contexts, Π, identity types, substitution into types, and the simplest substitutions proved. |
| [`Step84`](Step84.agda) | At a triangle, the points of a context with four levels are those of its lower three levels. |
| [`Step85`](Step85.agda) | At a triangle of the face, the points of an interpreted context are its points in the face's own model, under the hypotheses of OverModelData. |
| [`Step86`](Step86.agda) | Two triangles of a chain read their shared edge alike: restriction of the model to a face commutes with further restriction to an edge of that face. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Faces`](Faces/README.md) | The same at each of the four closed faces: 012, 013, 023, and 123. |
