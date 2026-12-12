// Ordinary Objective-C++ with no C++L in it: classes, a protocol, a category,
// ivars, properties, class and instance methods, `super`, selectors, C++
// objects held by an Objective-C object, and an Objective-C exception with its
// cleanup. Compiled by `cppl`, it is the program Clang compiles of it, and it
// behaves as that program does (RFC 0032 CLI-004). C++ exceptions in an
// Objective-C++ unit are in exceptions.mm.

#include "root.h"

#include <cstdio>
#include <string>
#include <vector>

@protocol Shape
- (int)area;
@end

@interface Rectangle : Root <Shape> {
    int width;
    int height;
    std::vector<int>* history;
    int _scale;
}
@property(nonatomic) int scale;
+ (id)withWidth:(int)w height:(int)h;
- (int)area;
- (int)perimeter;
@end

@implementation Rectangle
@synthesize scale = _scale;
+ (id)withWidth:(int)w height:(int)h {
    Rectangle* made = [self alloc];
    made->width = w;
    made->height = h;
    made->history = new std::vector<int>{w, h};
    made.scale = 1;
    return made;
}
- (int)area {
    return width * height * self.scale;
}
- (int)perimeter {
    history->push_back(2 * (width + height));
    return history->back();
}
- (void)dispose {
    delete history;
    [super dispose];
}
@end

@interface Square : Rectangle
+ (id)withSide:(int)side;
@end

@implementation Square
+ (id)withSide:(int)side {
    return [self withWidth:side height:side];
}
- (int)area {
    return [super area] + 1;
}
@end

@interface Rectangle (Describing)
- (std::string)describe;
@end

@implementation Rectangle (Describing)
- (std::string)describe {
    return "area " + std::to_string([self area]) + ", perimeter " + std::to_string([self perimeter]);
}
@end

static int thrown_and_cleaned() {
    int cleaned = 0;
    @try {
        @throw [Root alloc];
    } @catch (Root* caught) {
        [caught dispose];
        cleaned += 1;
    } @finally {
        cleaned += 10;
    }
    return cleaned;
}

int main() {
    Rectangle* rectangle = [Rectangle withWidth:3 height:4];
    Square* square = [Square withSide:5];
    id<Shape> shapes[] = {rectangle, square};
    int total = 0;
    for (id<Shape> shape : shapes) {
        total += [shape area];
    }
    rectangle.scale = 2;
    const SEL selector = @selector(perimeter);
    std::printf("%d %s %s %d %d\n", total, [rectangle describe].c_str(), [square describe].c_str(),
                selector != nullptr, thrown_and_cleaned());
    [rectangle dispose];
    [square dispose];
    return 0;
}
